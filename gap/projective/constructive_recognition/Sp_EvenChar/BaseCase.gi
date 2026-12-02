#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  This files's authors include Max Horn.
##
##  Copyright of recog belongs to its developers whose names are too numerous
##  to list here. Please refer to the COPYRIGHT file for details.
##
##  SPDX-License-Identifier: GPL-3.0-or-later
##
##
##  The orthogonal groups in Sp(6,q) and Sp(8,q), q even, from which
##  RECOG.FindStdGens_SpEven (see main.gi) starts the GoingUp of
##  RECOG.Sp_EvenGoingUp (see GoingUp.gi), and constructive recognition of
##  Sp(4,q), q even, in its natural representation.
##
#############################################################################

# Omega^+(6,q) in Sp(6,q), q >= 4 even, by the pair of RECOG.Omega_FinalDescent:
# a 4-stingray element s and an element j of odd order whose support D is
# a non-degenerate plane, with W = im(s-1) meeting D trivially, so that
# W + D = V. The quadratic forms with polar form beta which s preserves
# form a coset of {beta(-, c)^2 : c in Fix(s)}, and those of j one of
# {beta(-, c)^2 : c in Fix(j)}; as Fix(s) + Fix(j) = (W meet D)^perp = V,
# exactly one form Q is common to both. If it has type + and the Klein
# lifts of s and j generate SL(4,q), then <s, j> = Omega(V, Q). For q = 2
# no such pair generates Omega^+(6,2) (see RECOG.Omega_FinalDescent).
# <gens> generate Sp(6,q), and <form> is their alternating form, as a form
# record. Returns a record with components `slp`, for the standard
# generators of Omega^+(6,q) relative to `bas`, a standard basis of Q.
RECOG.Sp_EvenOmega6 := function(gens, f, form)
  local h, ord, pr, N, r, j, s, jm, quad, form6, base;

  h := GroupWithMemory(gens);
  ord := g -> Order(StripMemory(g));
  pr := ProductReplacer(GeneratorsOfGroup(h));
  repeat
    N := RECOG.GoingDownRandomBound;
    r := RECOG.FindStingrayElement(h, [4], N);
    j := fail;
    while r <> fail and j = fail and N > 0 do
      N := N - 1;
      j := RECOG.Omega_PlanePower(Next(pr), ord);
    od;
    if j = fail then
      continue;
    fi;
    s := StripMemory(r.element);
    jm := StripMemory(j);
    if RankMat(Concatenation(SemiEchelonMat(s - One(s)).vectors,
                             SemiEchelonMat(jm - One(jm)).vectors)) < 6 then
      continue;
    fi;
    quad := RECOG.InvariantQuadraticForm([s, jm], form.gram, f);
    if quad = fail then
      continue;
    fi;
    form6 := rec( gram := form.gram, frob := 1, field := f, quad := quad );
    if RECOG.FormOrthogonalType(form6, IdentityMat(6, f)) = "O+"
       and RECOG.GeneratesOmega6([s, jm], form6, f) <> fail then
      base := RECOG.FindStdGensOmega6([s, jm], form6, f);
      # [s, j] = [h^B, j] in [h, j]; s itself has no memory
      return rec( slp := CompositionOfStraightLinePrograms(base.slp,
                             CompositionOfStraightLinePrograms(
                                 StraightLineProgram([[[1, r.exponent], [2, 1]]], 2),
                                 SLPOfElms([r.candidate, j]))),
                  bas := base.bas );
    fi;
  until false;
end;

# Omega^+-(8,q) in Sp(8,q), q even, with generators with memory <G>: two
# 4-stingray elements whose bodies meet trivially span V and preserve
# exactly one common quadratic form, as in RECOG.Sp_EvenOmega6. Returns a
# record like that of RECOG.GoingDown, or fail after <N> random
# selections.
RECOG.Sp_EvenDuo8 := function(G, f, N)
  local r1, r2, s1, s2;

  while N > 0 do
    r1 := RECOG.FindStingrayElement(G, [4], N);
    if r1 = fail then
      return fail;
    fi;
    r2 := RECOG.FindStingrayElement(G, [4], r1.remaining);
    if r2 = fail then
      return fail;
    fi;
    N := r2.remaining;
    s1 := StripMemory(r1.element);
    s2 := StripMemory(r2.element);
    if RankMat(Concatenation(SemiEchelonMat(s1 - One(s1)).vectors,
                             SemiEchelonMat(s2 - One(s2)).vectors)) = 8 then
      return rec( gens := [s1, s2],
                  slp := CompositionOfStraightLinePrograms(
                             StraightLineProgram([[[1, r1.exponent],
                                                   [2, r2.exponent]]], 2),
                             SLPOfElms([r1.candidate, r2.candidate])),
                  bas := IdentityMat(8, f) );
    fi;
  od;
  return fail;
end;

# Omega^+(4,q), q even, as SL(2,q) x SL(2,q). Relative to a standard basis
# (e_1, f_1, e_2, f_2) of the quadratic form Q(x) = x_1 x_2 + x_3 x_4,
# phi(x) = [[x_1, x_3], [x_4, x_2]] has determinant Q(x), and (A, B) acts
# by phi(x) -> A^T phi(x) B. This is an isomorphism onto Omega^+(4,q),
# since both groups have order q^2 (q^2-1)^2.

# The vector x with phi(x) = <M>
RECOG.Sp4Even_TensorVector := M -> [M[1, 1], M[2, 2], M[1, 2], M[2, 1]];

# The matrix of (<A>, <B>) relative to the standard basis
RECOG.Sp4Even_TensorImage := function(A, B, f)
  local res;

  res := List(IdentityMat(4, f), x -> RECOG.Sp4Even_TensorVector(
             TransposedMat(A) * [[x[1], x[3]], [x[4], x[2]]] * B));
  ConvertToMatrixRep(res, f);
  return res;
end;

# The pair [A, B] in SL(2,q) x SL(2,q), q = Size(<f>), whose image is the
# 4x4 matrix <g>, or fail if <g> is not in Omega^+(4,q). The rows g_i give
# phi(e_1 g) = a_1^T b_1, phi(e_2 g) = a_1^T b_2 and phi(f_2 g) = a_2^T b_1
# for the rows a_i of A and b_i of B, which fixes them up to (A, B) ->
# (c A, B / c), and det(A) = 1 fixes c^2.
RECOG.Sp4Even_TensorFactors := function(g, f)
  local phi, N11, N12, N21, pos, k, l, A, B, c;

  phi := x -> [[x[1], x[3]], [x[4], x[2]]];
  N11 := phi(g[1]);
  N12 := phi(g[3]);
  N21 := phi(g[4]);
  pos := PositionProperty(Concatenation(N11), x -> not IsZero(x));
  if pos = fail then
    return fail;
  fi;
  k := QuoInt(pos + 1, 2);
  l := 2 - pos mod 2;
  A := [[N11[1, l], N11[2, l]] / N11[k, l],
        [N21[1, l], N21[2, l]] / N11[k, l]];
  B := [N11[k], N12[k]];
  if IsZero(DeterminantMat(A)) then
    return fail;
  fi;
  c := RECOG.SqrtFFE2(DeterminantMat(A)^-1, Size(f));
  A := ImmutableMatrix(f, c * A);
  B := ImmutableMatrix(f, B / c);
  if RECOG.Sp4Even_TensorImage(A, B, f) <> g then
    return fail;
  fi;
  return [A, B];
end;

# The Siegel transformation rho(v, w): x -> x + beta(x, w) v +
# beta(x, v) w + Q(w) beta(x, v) v of the standard quadratic form Q of type
# + on GF(q)^4, q = Size(<f>) even, for v singular and w orthogonal to v
# (see GoingUp.gi)
RECOG.Sp4Even_Siegel := function(v, w, f)
  local form, Jv, Jw;

  form := RECOG.ClassicalForm("O+", 4, f);
  Jv := form.gram * v;
  Jw := form.gram * w;
  return IdentityMat(4, f) + List(Jw, c -> c * v) + List(Jv, c -> c * w)
         + RECOG.FormQuadraticValue(form, w) * List(Jv, c -> c * v);
end;

# The map from SL(2,q), q = Size(<f>), to the elements with memory <elts>,
# whose images in SL(2,q) are <mats> and generate it
RECOG.Sp4Even_SL2Map := function(elts, mats, f)
  local sl2, std, fake;

  sl2 := RECOG.RecogniseSL2Natural(Group(GeneratorsWithMemory(mats)), f);
  std := ResultOfStraightLineProgram(SLPOfElms(sl2.all), elts);
  fake := RECOG.InitSLfake(f, 2);
  return A -> ResultOfStraightLineProgram(
                  RECOG.ExpressInStd_SL2(sl2.bas * A * sl2.basi, fake), std);
end;

# Omega^+(V,Q) = <a, b> for the elements with memory <a>, <b> of
# RECOG.Sp4Even_Omega4, a standard basis <B> of Q, and generators L, R
# with memory of its factors SL(2,q) x 1 and 1 x SL(2,q). For random
# z = (A, B') in <a, b>, z^|B'| = (A^|B'|, 1) is in L, and nontrivial
# unless |A| divides |B'|; in SL(2,q) the orders divide q-1, q+1 or are 2,
# so this happens often.
# Returns a function which maps the matrix, relative to B, of an element of
# Omega^+(V,Q) to that element, with memory, or fail if the images of a and
# b do not generate SL(2,q) on both factors, or if <N> random elements do
# not give generators of both factors, as for the graph of an automorphism.
RECOG.Sp4Even_OmegaWord := function(a, b, B, f, N)
  local Bi, pr, L, R, done, z, fac, o, InL, InR;

  Bi := B^-1;
  fac := List([a, b], x -> RECOG.Sp4Even_TensorFactors(
                               B * StripMemory(x) * Bi, f));
  if not ForAll([1, 2], i -> RECOG.GeneratesSL2(List(fac, x -> x[i]), f))
     then
    return fail;
  fi;
  pr := ProductReplacer([a, b]);
  L := rec( elts := [], mats := [] );
  R := rec( elts := [], mats := [] );
  done := F -> Length(F.mats) >= 2 and RECOG.GeneratesSL2(F.mats, f);
  while not (done(L) and done(R)) do
    if N = 0 then
      return fail;
    fi;
    N := N - 1;
    z := Next(pr);
    fac := RECOG.Sp4Even_TensorFactors(B * StripMemory(z) * Bi, f);
    o := List(fac, Order);
    if not done(L) and o[2] mod o[1] <> 0 then
      Add(L.elts, z^o[2]);
      Add(L.mats, fac[1]^o[2]);
    fi;
    if not done(R) and o[1] mod o[2] <> 0 then
      Add(R.elts, z^o[1]);
      Add(R.mats, fac[2]^o[1]);
    fi;
  od;

  InL := RECOG.Sp4Even_SL2Map(L.elts, L.mats, f);
  InR := RECOG.Sp4Even_SL2Map(R.elts, R.mats, f);
  return function(xb)
    local fac;
    fac := RECOG.Sp4Even_TensorFactors(xb, f);
    return InL(fac[1]) * InR(fac[2]);
  end;
end;

# A subgroup Omega^+(V,Q) of Sp(4,q), q even, as in RECOG.Sp_EvenOmega6:
# a and b of odd order whose supports im(a-1) and im(b-1) are planes
# spanning V preserve exactly one common quadratic form Q with polar form
# <F>. Of 176 sampled pairs for q = 4 to 32, 76 gave a form of type +, and
# 69 of these generated Omega^+(V,Q). <pr> is a product replacer of the
# group with memory, whose alternating form is <F>. Returns a record with components `bas`, a standard basis of
# Q, and `word`, the function of RECOG.Sp4Even_OmegaWord.
RECOG.Sp4Even_Omega4 := function(pr, F, f)
  local ord, plane, a, b, am, bm, form, B, word;

  ord := g -> Order(StripMemory(g));
  plane := function()
    local x;
    repeat
      x := RECOG.Omega_PlanePower(Next(pr), ord);
    until x <> fail;
    return x;
  end;
  repeat
    word := fail;
    a := plane();
    b := plane();
    am := StripMemory(a);
    bm := StripMemory(b);
    if RankMat(Concatenation(am - One(am), bm - One(bm))) < 4 then
      continue;
    fi;
    form := rec( gram := F, frob := 1, field := f,
                 quad := RECOG.InvariantQuadraticForm([am, bm], F, f) );
    if form.quad = fail
       or RECOG.FormOrthogonalType(form, IdentityMat(4, f)) <> "O+" then
      continue;
    fi;
    B := RECOG.FormStandardBasis(form, IdentityMat(4, f));
    ConvertToMatrixRep(B, f);
    word := RECOG.Sp4Even_OmegaWord(a, b, B, f, RECOG.GoingDownRandomBound);
  until word <> fail;
  return rec( bas := B, word := word );
end;

# Constructive recognition of Sp(4,q), q even, in its natural
# representation.
#
# RECOG.Sp4Even_Omega4 gives Omega^+(V,Q) for a quadratic form Q with
# polar form beta, as SL(2,q) x SL(2,q), so that each of its elements is a
# word. Relative to a standard basis of Q, which is one of beta, the
# standard generators delta, u, x and v = u of Sp(4,q) preserve Q and have
# supports of even dimension, so they lie in Omega^+(V,Q). The transvection
# t = T(f_1, 1) does not; it comes from the identity of GoingUp.gi,
#    rho^Q(v, w) rho^(Q o g^-1)(v, w) = T(v, beta(w, c)^2)
# for random g in Sp(V), Q o g^-1 = Q + beta(-, c)^2, v and w of
# RECOG.Sp_EvenTransvectionVectors, and an element h of Omega^+(V,Q) with
# v h = f_1. Then l = t^h' = T(e_1, 1) for h' = (e_1, f_1)(e_2, f_2) in
# Omega^+(V,Q), and s = l t l.
#
# Brooksbank (J. Algebra 320 (2008), Section 4.1, after Kantor and Seress)
# finds SL(2,q) x SL(2,q) = Sp(E) x Sp(E^perp) for planes E instead, as the
# derived group of <a, a^g>, which has this form with probability at least
# 1/640, and recognises Q(e) from it.
#
# <gens> must be 4x4 matrices over <f> generating Sp(4,q), q = Size(<f>)
# even. Returns a record as RECOG.FindStdGensSp4 does.
RECOG.FindStdGensSp4Even := function(gens, f)
  local h, pr, F, om, B, Bi, g, gm, tv, gi, T, form, v, y, e, rest, M, std,
        t, l, res;

  if NrRows(gens[1]) <> 4 then
    ErrorNoReturn("RECOG.FindStdGensSp4Even: <gens> must be 4x4 matrices");
  fi;
  if IsOddInt(Size(f)) then
    ErrorNoReturn("RECOG.FindStdGensSp4Even: <f> must have even order");
  elif Size(f) = 2 then
    # the elements of odd order of Omega^+(4,2) = S_3 x S_3 generate C_3 x C_3
    return RECOG.Sp_FinalDescentByBSGS(StripMemory(gens), f);
  fi;

  gens := StripMemory(gens);
  h := GroupWithMemory(gens);
  pr := ProductReplacer(GeneratorsOfGroup(h));
  F := RECOG.ClassicalInvariantForm("Sp", gens, f).gram;
  om := RECOG.Sp4Even_Omega4(pr, F, f);
  B := om.bas;
  Bi := B^-1;

  # T(v, 1), relative to B, where Q is the standard form of type +
  repeat
    g := Next(pr);
    gm := B * StripMemory(g) * Bi;
    tv := RECOG.Sp_EvenTransvectionVectors(gm, 4, 4, f);
  until tv <> fail;
  gi := gm^-1;
  T := om.word(RECOG.Sp4Even_Siegel(tv.v, tv.w, f))
       * om.word(RECOG.Sp4Even_Siegel(tv.v * gi, tv.w * gi, f))^g;

  # h = M^-1 for a standard basis M of Q with second vector v; swapping
  # e_2 and f_2 changes the Dickson invariant rank(M - 1) mod 2
  form := RECOG.ClassicalForm("O+", 4, f);
  v := tv.v;
  y := First(IdentityMat(4, f),
             x -> not IsZero(RECOG.FormValue(form, x, v)));
  y := y / RECOG.FormValue(form, y, v);
  e := y + RECOG.FormQuadraticValue(form, y) * v;
  rest := NullspaceMat(form.gram * TransposedMat([e, v]));
  M := Concatenation([e, v], RECOG.FormStandardBasis(form, rest));
  if IsOddInt(RankMat(M - One(M))) then
    M := M{[1, 2, 4, 3]};
  fi;
  ConvertToMatrixRep(M, f);

  std := RECOG.ClassicalStandardGenerators("Sp", 4, f);
  t := T^om.word(M^-1);
  l := t^om.word(PermutationMat((1, 2)(3, 4), 4, f));
  res := [l * t * l, t, om.word(std.delta), om.word(std.u), om.word(std.x)];
  Add(res, res[4]);
  Assert(1, List(res, x -> B * StripMemory(x) * Bi) = std.all);
  return rec( slp := SLPOfElms(res), bas := B );
end;
