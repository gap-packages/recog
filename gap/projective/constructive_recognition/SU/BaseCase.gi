#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  Copyright of recog belongs to its developers whose names are too numerous
##  to list here. Please refer to the COPYRIGHT file for details.
##
##  SPDX-License-Identifier: GPL-3.0-or-later
##
##
##  Recognition of SU(4,q) and FinalDescent for special unitary groups.
##  The recognition of SU(4,q) adapts the algorithm CRecogniseSp4 of
##  [Bro08] (doc/recog.bib), Section 4. [DR] is D. Rademacher,
##  "Constructive recognition of finite classical groups with stingray
##  elements", PhD thesis, RWTH Aachen University (2024).
##
#############################################################################

# For SU(d,q), d = 3 or 4, q even, in RECOG.FindStdGensSUBase: a
# homology g, which acts as a scalar mu on a hyperplane w^perp and
# otherwise on the non-degenerate line <w>. For d = 4, an element t whose
# characteristic polynomial is a linear factor times an irreducible cubic
# acts on <w> and on w^perp, where it lies in a cyclic torus of order
# q^3+1, so g = t^(q^2-q+1). For d = 3, t = diag(a, a^(q-1), a^-q) on a
# basis e, w, f with a hyperbolic pair e, f, which has eigenvalues in
# GF(q^2), gives g = t^(q-1) = diag(b, b^-2, b), b = a^(q-1); g is no
# scalar if b^3 <> 1, so this needs q > 2. Brooksbank (J. Symbolic
# Comput. 35 (2003), 6.3.2) takes such a g from a ppd element.
# For random r, g and g^r preserve E1 = <w, wr> and act as mu on E1^perp,
# so their commutators act on E1 and fix E1^perp, and those of the normal
# closure of [g, g^r] in <g, g^r> often generate SU(E1) = SL(2,q). This
# follows the base cases of degree 3 and 4 of Dietrich, Leedham-Green,
# Luebeck and O'Brien (J. Algebra 391 (2013), Remark 5.7).
# <h> is the group with memory, <pr> a product replacer for it, <form> its
# form. Returns a record with components `gens`, elements of h which
# generate SU(E1) on E1 and fix E1^perp, and `B`, a basis b1, ..., bd
# with a hyperbolic pair b1, bd of E1 and a basis of E1^perp, a
# hyperbolic pair b2, b3 for d = 4 and b2 with beta(b2, b2) = 1 for d = 3.
RECOG.SU_BaseSU2Even := function(h, pr, form, f)
  local d, q, fq, R, t, fac, lin, g, gm, w, r, gr, E1, E2, B, Bi, c, gens,
        mats;

  d := NrRows(StripMemory(GeneratorsOfGroup(h)[1]));
  q := RootInt(Size(f), 2);
  fq := GF(q);
  R := PolynomialRing(f);
  while true do
    t := Next(pr);
    if d = 4 then
      fac := Factors(R, CharacteristicPolynomial(f, f, StripMemory(t)));
      if SortedList(List(fac, Degree)) <> [1, 3] then
        continue;
      fi;
      g := t^(q^2 - q + 1);
      if RECOG.IsScalarMat(StripMemory(g)) then
        continue;
      fi;
      lin := First(fac, x -> Degree(x) = 1);
      w := NullspaceMat(StripMemory(t) + Value(lin, Zero(f))
                        * One(StripMemory(t)))[1];
    else
      g := t^(q - 1);
      gm := StripMemory(g);
      if RECOG.IsScalarMat(gm) then
        continue;
      fi;
      # lin = x - lambda for the eigenvalue lambda of g on w^perp, the
      # double root; then the rows of g - lambda span <w>
      fac := Factors(R, CharacteristicPolynomial(f, f, gm));
      lin := First(fac, x -> Degree(x) = 1 and Number(fac, y -> y = x) = 2);
      if lin = fail then
        continue;
      fi;
      gm := gm + Value(lin, Zero(f)) * One(gm);
      if RankMat(gm) <> 1 then
        continue;
      fi;
      w := BaseMat(gm)[1];
    fi;
    r := PseudoRandom(h);
    E1 := [w, w * StripMemory(r)];
    if RankMat(RECOG.FormGram(form, E1)) < 2 then
      continue;
    fi;
    E1 := RECOG.FormHyperbolicPair(form, E1);
    E2 := NullspaceMat(form.gram
                       * TransposedMat(RECOG.FormConjugate(form, E1)));
    B := Concatenation([E1[1]], RECOG.SU_BasePerp(form, E2), [E1[2]]);
    ConvertToMatrixRep(B, f);
    Bi := B^-1;
    gr := g^r;
    c := Comm(g, gr);
    gens := [c, c^g, c^gr, c^(g * gr)];
    mats := List(gens, x -> (B * StripMemory(x) * Bi){[1, d]}{[1, d]});
    if IsSubset(fq, FieldOfMatrixList(mats))
       and RECOG.GeneratesSL2(List(mats, x -> ImmutableMatrix(fq, x)),
                              fq) then
      return rec( gens := gens, B := B );
    fi;
  od;
end;

# A basis of the orthogonal complement <E2> of E1 in
# RECOG.FindStdGensSUBase: a hyperbolic pair for a plane, w with
# beta(w, w) = 1 for a line
RECOG.SU_BasePerp := function(form, E2)
  if Length(E2) = 2 then
    return RECOG.FormHyperbolicPair(form, E2);
  fi;
  return RECOG.FormAnisotropicBasis(form, E2, E2 * form.gram);
end;

# Constructive recognition of SU(d,q), d = 3 or 4, q <> 2, in its natural
# representation.
#
# The plan is that of [Bro08], Sections 4.1 to 4.3, for Sp(4,q), as in
# RECOG.FindStdGensSp4: the centraliser of an involution j <> -1 by Bray's
# method (J. N. Bray, Arch. Math. 74 (2000)), its factor K1 = SU(E1),
# which is SL(2,q), and Q(b) for b in E1, the unipotent radical of the
# stabiliser of <b>, whose centre is a root group T of K1 and whose
# elements are written by linear algebra in Q(b)/T. Here E1 is the
# (-1)-eigenspace of j, a non-degenerate plane, and E2 = E1^perp the
# other one, a plane for d = 4 and a line for d = 3. For a hyperbolic
# pair b1, bd of E1 and the basis of E2 of RECOG.SU_BasePerp, each
# standard generator lies in K1, in Q(b1) or in Q(bd), or is a product of
# such elements. It deviates in three steps:
#  - [Bro08] recognises both factors of the centraliser. Here only K1 is
#    recognised: [Bro08] needs L2 = SU(E2) for Q(b) = <T, u0^L2> (Section
#    4.3), which the next step replaces.
#  - [Bro08] takes u0 = [h, h1] for a torus element h of <T, T^g>, found
#    by recognising <T, T^g> as SL(2,q), and h1 that of K1. Here [n^2, j]
#    for a Weyl element n written down from T and T^g, and its conjugates
#    by the torus of K1, span Q(b)/T (see MakeQ). No success probability
#    is proven for this step; the rank checks keep the result correct, so
#    only the running time is at stake.
#  - [Bro08] returns the generating set (18) of its Section 4.4. Here the
#    standard generators of [EHNPR] (see ../GoingDown.gi) are written from
#    K1, Q(b1) and Q(bd).
#
# Brooksbank's algorithms for SU(3,q) and SU(4,q) in their natural
# representation (J. Symbolic Comput. 35 (2003), Sections 6.3 and 6.4)
# build the same Q(b), but find the SL(2,q) from ppd elements and Q(b)
# from SL(2,q) resp. SU(3,q) subgroups; for SU(4,q) they assume q >= 16.
#
# For q even there is no involution with two eigenspaces: K1 and E1 come
# from RECOG.SU_BaseSU2Even, and Q(b) from the centraliser of a
# transvection of K1 (see MakeQ), as [EHNPR] sketches in its remark on the
# routes of the final descent, case (5).
#
# <gens> must generate SU(d,q) as matrices over <f> = GF(q^2).
# Returns a record with the following components:
#  - `slp`: SLP in <gens> whose i-th result is bas^-1 * std[i] * bas for
#    std = RECOG.ClassicalStandardGenerators("SU", d, <f>).all
#  - `bas`: a d x d matrix whose rows are a standard basis, (e1,f1,e2,f2)
#    or (e1,f1,w1), of a scalar multiple of the hermitian form which
#    <gens> preserve
RECOG.FindStdGensSUBase := function(gens, f)
  local d, mid, q, ext, e, w, alpha, fq, form, h, ord, pr, j, B, Bi, InB,
        D, Di, OnE1, k1, k1mats, c, k, sl2, k1std, W, InK1, cb, MakeQ,
        Q1, Qd, Elm, Upper, Lower, std, OnB, v, y, res, sform, E, Rho, A, a,
        s;

  d := NrRows(gens[1]);
  if not d in [3, 4] then
    ErrorNoReturn("RECOG.FindStdGensSUBase: <gens> must be 3x3 or 4x4 ",
                  "matrices");
  fi;
  mid := [2 .. d - 1];
  q := RootInt(Size(f), 2);
  ext := DegreeOverPrimeField(f);
  e := ext / 2;
  w := PrimitiveRoot(f);
  alpha := RECOG.UnitaryAlpha(f);   # alpha^q = -alpha
  fq := GF(q);
  form := RECOG.ClassicalInvariantForm("SU", gens, f);
  h := GroupWithMemory(gens);
  ord := m -> Order(StripMemory(m));
  pr := ProductReplacer(GeneratorsOfGroup(h));

  # K1 consists of the matrices over GF(q) on the basis b1, alpha*bd of E1
  D := DiagonalMat([One(f), alpha]);
  Di := D^-1;
  OnE1 := xb -> ImmutableMatrix(fq, D * xb{[1,d]}{[1,d]} * Di);

  if IsEvenInt(q) then
    k1 := RECOG.SU_BaseSU2Even(h, pr, form, f);
    B := k1.B;
    k1 := k1.gens;
    Bi := B^-1;
    InB := g -> B * StripMemory(g) * Bi;
    k1mats := List(k1, x -> OnE1(InB(x)));
  else
    # for d = 3, -1 has determinant -1, so j <> -1 holds
    repeat
      j := RECOG.InvolutionSearcher(pr, ord, 100);
    until j <> fail and not IsOne(-StripMemory(j));

    # the basis b1, ..., bd has the antidiagonal Gram matrix of SU(d,q)
    # in GAP; (v,b_i) is the entry d+1-i of v on it
    B := RECOG.FormHyperbolicPair(form, RECOG.FixspaceMat(-StripMemory(j)));
    B := Concatenation([B[1]], RECOG.SU_BasePerp(form,
                           RECOG.FixspaceMat(StripMemory(j))), [B[2]]);
    ConvertToMatrixRep(B, f);
    Bi := B^-1;
    InB := g -> B * StripMemory(g) * Bi;

    # For an element c = (A1, A2) of the centraliser of j, c^|A2| is in K1.
    # For small q it is often central, as |A1| divides |A2|; K1 is normal
    # in the centraliser, so a conjugate by c of an element found before is
    # used instead.
    k1 := [];
    k1mats := [];
    repeat
      c := RECOG.CentralisingElementOfInvolution(pr, ord, j);
      k := c^Order(InB(c){mid}{mid});
      if RECOG.IsScalarMat(OnE1(InB(k))) then
        if k1 = [] then
          continue;
        fi;
        k := k1[Length(k1)]^c;
      fi;
      Add(k1, k);
      Add(k1mats, OnE1(InB(k)));
    until Length(k1) >= 2 and RECOG.GeneratesSL2(k1mats, fq);
  fi;
  sl2 := RECOG.RecogniseSL2Natural(Group(k1mats), fq);
  k1std := ResultOfStraightLineProgram(sl2.slpstd, k1);
  W := RECOG.SL_RewriteSetup(2, fq);
  # the element of K1 which is xb on the basis b1, ..., bd
  InK1 := xb -> ResultOfStraightLineProgram(
              RECOG.SL_Rewrite(W, sl2.bas * OnE1(xb) * sl2.basi), k1std);

  # Q(b), b = b_pos, acts trivially on b^perp/<b>; its centre is the root group
  # T = {v -> v + t*(v,b)*b} of K1, and u in Q(b) maps v in E2 to
  # v + lam(v)*b, which identifies Q(b)/T with the dual of E2.
  # For a random g, T and T^g generate SU(<b,bg>), which contains n^2 = -1
  # on <b,bg> and 1 on its complement for a Weyl element n. Modulo Q(b), j
  # is central in the stabiliser of <b>, and j acts as -1 on Q(b)/T, so
  # [n^2,j] is in Q(b), and outside T unless <b,bg> = E1.
  # For q even, n^2 = 1 and there is no such j. There t1 in T is an
  # involution, whose centraliser lies in the stabiliser of <b>; write an
  # element of it as c = x l, x in Q(b), l in the Levi factor which contains
  # the torus element z of K1. As z commutes with l and acts on Q(b)/T as a
  # scalar other than 1, [c, z] lies in Q(b), and outside T unless x does.
  cb := CanonicalBasis(f);
  MakeQ := function(pos)
    local pos2, Lam, t1, z, U, vecs, g, gb, kappa, t2, n, u, l, i;

    pos2 := d + 1 - pos;
    Lam := xb -> Concatenation(List(mid, i -> Coefficients(cb, xb[i,pos])));
    t1 := IdentityMat(d, f);
    t1[pos2,pos] := alpha;
    t1 := InK1(t1);
    # conjugation by z multiplies lam by Z(q) or its inverse
    z := DiagonalMat(Concatenation([Z(q)], List(mid, i -> One(f)),
                                   [Z(q)^-1]));
    z := InK1(z);
    U := [];
    vecs := [];
    while Length(U) < (d - 2) * ext do
      if IsEvenInt(q) then
        u := Comm(RECOG.CentralisingElementOfInvolution(pr, ord, t1), z);
      else
        g := PseudoRandom(h);
        gb := InB(g);
        kappa := gb[pos,pos2];
        if IsZero(kappa) then
          continue;
        fi;

        # on the basis b, bg/kappa of <b,bg>, n = [[0,beta],[-1/beta,0]]
        # for beta = alpha*kappa^(q+1)
        t2 := IdentityMat(d, f);
        t2[pos2,pos] := -1 / (alpha * kappa^(q+1));
        n := g^-1 * t1 * g * InK1(t2) * g^-1 * t1 * g;
        u := Comm(n^2, j);
      fi;
      for i in [1..e] do
        l := Lam(InB(u));
        if RankMat(Concatenation(vecs, [l])) > Length(vecs) then
          Add(vecs, l);
          Add(U, u);
        fi;
        u := u^z;
      od;
    od;
    return rec( U := U, inv := vecs^-1, Lam := Lam );
  end;
  Q1 := MakeQ(1);
  Qd := MakeQ(d);

  # the element of Q which is xb on the basis b1, ..., bd
  Elm := function(Q, xb)
    local sol, Y;
    sol := IntVecFFE(Q.Lam(xb) * Q.inv);
    Y := Product([1..Length(Q.U)], i -> Q.U[i]^sol[i]);
    return Y * InK1(InB(Y)^-1 * xb);
  end;

  std := RECOG.ClassicalStandardGenerators("SU", d, f);
  if d = 3 then
    # the standard basis is (b1, b3, b2), and OnB gives the matrix on
    # b1, b2, b3 of a matrix relative to it. x = rho(f_1, -w_1, c) lies in
    # Q(b3), and y is the product of rho in Q(b1) and Q(b3) and s^-1 of
    # RECOG.SU_GoingUpWords, for the Siegel transformations
    # rho(p, z, lam): v -> v + beta(v, z) p - beta(v, p) z
    # + lam beta(v, p) p
    OnB := m -> m{[1, 3, 2]}{[1, 3, 2]};
    sform := RECOG.ClassicalForm("SU", 3, f);
    E := IdentityMat(3, f);
    Rho := function(p, z, lam)
      local beta;
      beta := {u, v} -> RECOG.FormValue(sform, u, v);
      return List(E, v -> v + beta(v, z) * p - beta(v, p) * z
                          + lam * beta(v, p) * p);
    end;
    A := alpha * w;
    a := RootFFE(f, -(A + A^q), q + 1);
    s := InK1(OnB(std.s));
    y := Elm(Qd, OnB(Rho(E[2], a * E[3], A)))
         * Elm(Q1, OnB(Rho(E[1], -(a / A) * E[3], A^-q)))
         * Elm(Qd, OnB(Rho(E[2], a * A^(q - 1) * E[3], A))) * s^-1;
    v := s^0;
    res := [s, InK1(OnB(std.t)), InK1(OnB(std.delta)), v, v,
            Elm(Qd, OnB(std.x)), y];
    B := B{[1, 3, 2]};
    Assert(1, List(res, g -> B * StripMemory(g) * B^-1) = std.all);
    return rec( slp := SLPOfElms(res), bas := B );
  fi;

  # root elements of the Levi factor SL(2,q^2) on <b1,b2> + <b3,b4>
  Upper := function(a)
    local m;
    m := IdentityMat(4, f);
    m[1,2] := a;
    m[3,4] := -a^q;
    return Elm(Qd, m);
  end;
  Lower := function(a)
    local m;
    m := IdentityMat(4, f);
    m[2,1] := a;
    m[4,3] := -a^q;
    return Elm(Q1, m);
  end;

  # the standard basis is (b1, b4, b2, b3), and OnB gives the matrix on
  # b1, ..., b4 of a matrix relative to it
  OnB := m -> m{[1, 3, 4, 2]}{[1, 3, 4, 2]};
  # u = v swaps b1, b2 and b3, b4; y is diag(w, 1/w) on <b1,b2>
  v := Upper(One(f)) * Lower(-One(f)) * Upper(One(f))
       * InK1(DiagonalMat([-1, 1, 1, -1] * One(f)));
  y := Upper(w) * Lower(-1/w) * Upper(w)
       * Upper(-One(f)) * Lower(One(f)) * Upper(-One(f));
  res := [InK1(OnB(std.s)), InK1(OnB(std.t)), InK1(OnB(std.delta)), v, v,
          Elm(Qd, OnB(std.x)), y];
  B := B{[1, 4, 2, 3]};
  Assert(1, List(res, g -> B * StripMemory(g) * B^-1) = std.all);
  return rec( slp := SLPOfElms(res), bas := B );
end;

# The FinalDescent for SU(d,q0), d = 5 or 6, q0 >= 4 even, with the same
# input and output as RECOG.SU_FinalDescent. The p'-parts of random
# elements give elements j of odd order whose support im(j-1) is a
# non-degenerate plane D. Two of them, with D_1 + D_2 non-degenerate of
# dimension 4, act on that space W and fix W^perp; their restrictions to W
# generate SU(W) with a probability bounded below for q0 > 4 by
# Praeger, Seress and Yalcinkaya (J. Group Theory 9 (2006)), as cited by
# Dietrich, Leedham-Green, Luebeck and O'Brien (J. Algebra 391 (2013),
# Theorem 5.1, the case l = 2 of their FirstSX); the naming test checks it.
# [EHNPR] sketches this route in its remark on the routes of the final
# descent, case (5).
RECOG.SU_FinalDescentEven := function(gens, f, N)
  local d, h, form, plane, a, b, W, Wperp, H4, su4;

  d := NrRows(gens[1]);
  # the form below needs an absolutely irreducible group
  if not MTX.IsAbsolutelyIrreducible(GModuleByMats(gens, f)) then
    return fail;
  fi;
  h := GroupWithMemory(gens);
  form := RECOG.ClassicalInvariantForm("SU", gens, f);

  # an element j of odd prime power order with a non-degenerate plane as
  # support, as a record with components `j` and `D`, a basis of the plane,
  # or fail once N random selections are used up
  plane := function()
    local t, o, r, j, D;
    while N > 0 do
      N := N - 1;
      t := PseudoRandom(h);
      o := Order(StripMemory(t));
      for r in Set(FactorsInt(o)) do
        if r = 2 then
          continue;
        fi;
        j := t^(o / r^Number(FactorsInt(o), x -> x = r));
        D := StripMemory(j) - One(StripMemory(j));
        if RankMat(D) = 2 then
          D := BaseMat(D);
          if RankMat(RECOG.FormGram(form, D)) = 2 then
            return rec( j := j, D := D );
          fi;
        fi;
      od;
    od;
    return fail;
  end;

  Info(InfoRecog_ClassicalNatural, 1, "SU_n: base case SU(4,",
       RootInt(Size(f), 2), ")");
  while true do
    a := plane();
    b := plane();
    if b = fail then
      return fail;
    fi;
    W := Concatenation(a.D, b.D);
    if RankMat(W) < 4 or RankMat(RECOG.FormGram(form, W)) < 4 then
      continue;
    fi;
    H4 := List([a.j, b.j], j -> List(W * StripMemory(j),
                                       v -> SolutionMat(W, v)));
    Perform(H4, function(x) ConvertToMatrixRep(x, f); end);
    if FieldOfMatrixList(H4) = f and RecogniseClassical(Group(H4),
           rec(case := "unitary")).isSUContained = true then
      break;
    fi;
  od;
  Wperp := NullspaceMat(form.gram
                        * TransposedMat(RECOG.FormConjugate(form, W)));
  su4 := RECOG.FindStdGensSUBase(H4, f);
  return rec( slp := CompositionOfStraightLinePrograms(su4.slp,
                         SLPOfElms([a.j, b.j])),
              bas := Concatenation(su4.bas * W, Wperp) );
end;

# The FinalDescent for SU(d,2), 4 <= d <= 10, with the same input and
# output as RECOG.SU_FinalDescent. The routes for q0 >= 4 fail over GF(4):
# the torus of SU(2,2) is trivial, and two elements of order 3 with planes
# as supports generate a group of order at most 324 on their sum. Here
# a and b, powers of random elements, have orders 5 and 3 and supports
# of dimensions 4 and 2; being semisimple, they fix the orthogonal
# complement of their support. If W, the sum of the supports, is
# non-degenerate of dimension 6, then <a, b> acts on W and fixes W^perp.
# In SU(d,2), 6 <= d <= 10, the restrictions generated SU(W) for 151 of
# 200 pairs; no lower bound is known, and the naming test checks it.
# SU(6,2) acts on 693 isotropic points, SU(10,2) on 174933, so a
# stabiliser chain of SU(6,2) gives the standard generators of SU(4,2).
# Dietrich, Leedham-Green, Luebeck and O'Brien (J. Algebra 391 (2013),
# Section 10.1) also take SU(d,2), d in 5, 6, 7, 9, as individual base
# cases, solved by CompositionTree.
RECOG.SU_FinalDescentQ2 := function(gens, f)
  local d, form, B, std, G, slp, h, power, a, b, W, H6, six, Wperp;

  d := NrRows(gens[1]);
  form := RECOG.ClassicalInvariantForm("SU", StripMemory(gens), f);

  if d <= 6 then
    Info(InfoRecog_ClassicalNatural, 1, "SU_n: base case SU(4,2)");
    B := RECOG.FormStandardBasis(form, IdentityMat(d, f));
    ConvertToMatrixRep(B, f);
    std := List(RECOG.ClassicalStandardGenerators("SU", 4, f).all,
                x -> B^-1 * DirectSumMat(x, IdentityMat(d - 4, f)) * B);
    G := Group(StripMemory(gens));
    SetSize(G, 2^(d * (d - 1) / 2) * Product([2 .. d], i -> 2^i - (-1)^i));
    slp := RECOG.FindStdGensUsingBSGS(G, std, false, false);
    return rec( slp := slp, bas := B );
  fi;

  h := GroupWithMemory(gens);

  # a power of a random element of h of order r whose support has
  # dimension k, as a record with components `j` and `D`, a basis of the
  # support
  power := function(r, k)
    local t, o, j, D;
    while true do
      t := PseudoRandom(h);
      o := Order(StripMemory(t));
      if o mod r = 0 then
        j := t^(o / r);
        D := StripMemory(j) - One(StripMemory(j));
        if RankMat(D) = k then
          return rec( j := j, D := BaseMat(D) );
        fi;
      fi;
    od;
  end;

  while true do
    a := power(5, 4);
    b := power(3, 2);
    W := Concatenation(a.D, b.D);
    if RankMat(W) < 6 or RankMat(RECOG.FormGram(form, W)) < 6 then
      continue;
    fi;
    H6 := List([a.j, b.j], j -> List(W * StripMemory(j),
                                       v -> SolutionMat(W, v)));
    Perform(H6, function(x) ConvertToMatrixRep(x, f); end);
    if FieldOfMatrixList(H6) = f and RecogniseClassical(Group(H6),
           rec(case := "unitary")).isSUContained = true then
      break;
    fi;
  od;
  Wperp := NullspaceMat(form.gram
                        * TransposedMat(RECOG.FormConjugate(form, W)));
  six := RECOG.SU_FinalDescentQ2(H6, f);
  return rec( slp := CompositionOfStraightLinePrograms(six.slp,
                         SLPOfElms([a.j, b.j])),
              bas := Concatenation(six.bas * W, Wperp) );
end;

# FinalDescent of [EHNPR] (see ../GoingDown.gi; 'Terminal groups and
# initial groups', 'The final descent') for SU: <gens> are d x d
# matrices generating a subgroup of SU(d,q0) over <f> = GF(q0^2), d = 6
# or 5, usually all of it, or SU(d,2) for 4 <= d <= 10
# (RECOG.SU_FinalDescentQ2, which needs all of it). The
# centraliser of an involution with eigenspaces of dimension 4 and d-4
# contains SU(4,q0) on the first; elements of it, powered to act trivially
# on the second, generate it. SU(5,q0) is below the terminal degree of
# [EHNPR], which cites Brooksbank (LMS J. Comput. Math. 6 (2003)) for it;
# here it takes this descent and the GoingUp. For q0 >= 4 even this
# calls RECOG.SU_FinalDescentEven.
# [EHNPR] leaves the final descent open, with [LGO09] as a reference
# solution. This follows the route of [DR] which [EHNPR] sketches in that
# section: Algorithm 16 of [DR] (Section 5.1.3, after [LGO09], Sections 8,
# 11 and 12), with the centraliser from Bray's method. Unlike [DR], it
# takes either eigenspace of dimension 4, as -1 is in SU(6,q0). It adds
# powered elements one at a time and names the group after each, as no
# fixed number of elements from Bray's method is known to suffice; the
# expected number is bounded (basecases.tex in the repository of [EHNPR],
# lemma on SU(4,q0) and primitive prime divisors of q0^6-1).
# Returns fail after <N> involution searches and elements without success,
# else a record with the following components:
#  - `slp`: SLP in <gens> for the standard generators of an SU(4,q0)
#  - `bas`: a d x d matrix whose first four rows are a standard basis
#    (e1,f1,e2,f2), for a scalar multiple of the form, of the space on
#    which this SU(4,q0) acts and whose last d-4 span its fixed space;
#    relative to bas the standard generators are those of
#    RECOG.ClassicalStandardGenerators("SU",4,<f>), extended by the
#    identity on the last d-4 rows
RECOG.SU_FinalDescent := function(gens, f, N)
  local d, q, q0, h, hasExpectedType, pr, invo, plus, minus, four, two,
        newbasis, InB, y, H4, c, k, k4, isNew, su4;

  d := NrRows(gens[1]);
  if Size(f) = 4 then
    return RECOG.SU_FinalDescentQ2(gens, f);
  fi;
  if not d in [5, 6] then
    ErrorNoReturn("RECOG.SU_FinalDescent: <gens> must be 5x5 or 6x6 ",
                  "matrices");
  fi;
  if IsEvenInt(Size(f)) then
    return RECOG.SU_FinalDescentEven(gens, f, N);
  fi;

  q := Size(f);
  q0 := RootInt(q, 2);
  h := GroupWithMemory(gens);
  hasExpectedType := H -> FieldOfMatrixList(H) = f and
      RecogniseClassical(Group(H),
                         rec(case := "unitary")).isSUContained = true;

  # As q0 is odd, an involution is diagonalisable with eigenvalues 1 and
  # -1, and its determinant 1 makes the dimension of the (-1)-eigenspace
  # even. So for d = 6 an involution other than -1 has eigenspaces of
  # dimension 4 and 2, which are orthogonal; for d = 5 that of -1 must
  # have dimension 4, not 2.
  Info(InfoRecog_ClassicalNatural,1,"SU_n: base case SU(4,",q0,")");
  pr := ProductReplacer(GeneratorsOfGroup(h));
  repeat
    if N = 0 then
      return fail;
    fi;
    N := N - 1;
    invo := RECOG.InvolutionSearcher(pr, g -> Order(StripMemory(g)), 100);
    if invo <> fail then
      plus := RECOG.FixspaceMat(StripMemory(invo));
      minus := RECOG.FixspaceMat(-StripMemory(invo));
    fi;
  until invo <> fail and 4 in [Length(plus), Length(minus)];
  if Length(plus) = 4 then
    four := plus;
    two := minus;
  else
    four := minus;
    two := plus;
  fi;
  newbasis := Concatenation(four, two);
  ConvertToMatrixRep(newbasis, f);

  # y collects elements of the centraliser, powered to act trivially on
  # <two>, and H4 their blocks on <four>. An involution modulo scalars on
  # <four> is left out: the even case of Bray's method gives only such
  # elements, and naming the group with one more of them rarely succeeds.
  InB := g -> newbasis * StripMemory(g) * newbasis^-1;
  y := [];
  H4 := [];
  repeat
    if N = 0 then
      return fail;
    fi;
    N := N - 1;
    c := RECOG.CentralisingElementOfInvolution(pr, RECOG.ProjectiveOrder,
                                               invo);
    k := c^Order(InB(c){[5 .. d]}{[5 .. d]});
    k4 := InB(k){[1 .. 4]}{[1 .. 4]};
    isNew := not RECOG.IsScalarMat(k4^2);
    if isNew then
      Add(y, k);
      Add(H4, k4);
    fi;
  until isNew and Length(y) >= 2 and hasExpectedType(H4);

  su4 := RECOG.FindStdGensSUBase(H4, f);
  return rec( slp := CompositionOfStraightLinePrograms(su4.slp, SLPOfElms(y)),
              bas := Concatenation(su4.bas * four, two) );
end;
