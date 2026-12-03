#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  This file's authors include Max Horn.
##
##  Copyright of recog belongs to its developers whose names are too numerous
##  to list here. Please refer to the COPYRIGHT file for details.
##
##  SPDX-License-Identifier: GPL-3.0-or-later
##
##
##  The GoingUp for special linear groups, from SL(2,q) to SL(d,q)
##  in one step, proposed by Till Eisenbrand for [EHNPR] (see
##  ../GoingDown.gi; alternative-goingup-sl.tex in its repository).
##
##  Let V = U + T with U = <e, f>, H = SL(U) fixing T pointwise, and
##  <x|e>, <x|f> the coordinates of x at e and f relative to a basis
##  (e, f, basis of T). For a functional w, T(w, x) is the transvection
##  z -> z + w(z) x; <.|f> is written f. For a random g in G = SL(V):
##
##   1. e must be a cyclic vector, e g^d = sum_j a_j e g^j. With b_1 = e
##      and b_(i+1) = b_i g - a_(d-i) e, and the functional w_R with
##      w_R(b_1) = 0 and w_R(b_(i+1)) = -a_(d-i), c = g T(w_R, e) is the
##      signed cycle b_1 -> ... -> b_d -> (-1)^(d-1) b_1.
##   2. Besides c, only L = T(w_2, e) is needed, for the coordinate w_2 at
##      b_2: it maps b_2 to b_2 + b_1 and fixes the other b_i. Both
##      transvections have centre e. H contains T(f, e). For i >= 1 let
##      e g^-i = alpha e + beta f + (a vector of T), and p_i =
##      (alpha e + beta f) g^i, so e - p_i lies in T g^i. The functional
##      y_i = (beta <.|e> - alpha <.|f>) g^-i vanishes on T g^i and on e,
##      and k_i(a) = T(a y_i, p_i) lies in H^(g^i), where it is the
##      conjugate of the transvection I + a (beta, -alpha)^T (alpha, beta)
##      of H, and fixes e. So T(phi, e)^(k_i(a)) =
##      T(phi - a phi(p_i) y_i, e) for every functional phi vanishing on
##      e, and for K = k_(i_1)(a_1) ... k_(i_r)(a_r), i_1 < ... < i_r,
##      T(f, e)^K = T(f + sum_j t_j y_(i_j), e), with the a_j determined by
##      the t_j one after the other. As a word,
##        K = g^-i_1 h_1 g^-(i_2 - i_1) h_2 ... h_r g^i_r
##      with h_j in H. An i with phi(p_i) = 0 for the current phi is left
##      to a later product, which it can start if <p_i|f> <> 0, so only
##      such i are used. The products of the T(., e) are sums of the
##      functionals.
##      [EHNPR] uses one commutator [T(f, e), k_i(a)] = T(t y_i, e) for
##      each i instead.
##   3. w_R and w_2 must be combinations of f and the y_i, which is
##      linear algebra on the values at the e g^j, 0 <= j < d: those of
##      y_i are beta <e g^(j-i)|e> - alpha <e g^(j-i)|f>. So g enters
##      only through the orbit e, e g, ..., e g^d (see
##      RECOG.SL_GoingUpData).
##   4. The standard generators relative to the b_i, up to signs, are
##      short words in c, L and H.
##
#############################################################################

# The number N of powers g^i which the GoingUp for SL(<d>,<q>)
# tries: it needs d - 2 independent y_i with <p_i|f> <> 0, which behave
# like random vectors; e g^-i has alpha = beta = 0 for one i in q^2, and
# <p_i|f> = 0 for one in q of the others
RECOG.SL_GoingUpPowers := {d, q} ->
    QuoInt((d + 20) * q^3, (q - 1)^2 * (q + 1)) + 10;

# The linear algebra of the GoingUp for the element <g> of
# SL(<d>,q), q = Size(<f>): <e> and <fv> are the vectors e and f, <c1> and
# <c2> the functionals <.|e> and <.|f>, as vectors, and the i <= <N> are
# tried. Only the orbit e, e g, ..., e g^d is computed: the sequences
# <e g^k|e> and <e g^k|f>, k in Z, satisfy the linear recurrence with the
# characteristic polynomial x^d - sum_j a_j x^j of g, and f is a
# combination of the e g^j.
# Returns fail if e is not cyclic for g, false if w_R or w_2 is no
# combination of f and the y_i, as happens if g leaves a subspace of T
# invariant, and otherwise a record with the following components:
#  - `basis`: the b_i, as a matrix
#  - `alpha`, `beta`: alpha and beta for 1 <= i <= N
#  - `E1`, `E2`, `F1`, `F2`: <e g^k|e>, <e g^k|f>, <f g^k|e> and
#    <f g^k|f> for 1 <= k <= N
#  - `D0`: <p_i|f> for 1 <= i <= N
#  - `R`, `L`: for w_R and w_2, a record with the coefficient `lambda` of
#    f and the list `terms` of the [i, t] with t <> 0 the coefficient of
#    y_i, by increasing i
#  - `lambda2`: w_2(f)
RECOG.SL_GoingUpData := function(f, d, g, e, fv, c1, c2, N)
  local q, one, zero, K, i, top, solve, T, a, a0, phi, o, extend, E1, E2,
        alpha, beta, F1, F2, D0, cand, row, rows, solveL, xs, r, sols, res,
        k, sol, Lmat;

  q := Size(f);
  one := One(f);
  zero := Zero(f);

  # K[k+1] = e g^k
  K := [e];
  for i in [1 .. d] do
    K[i + 1] := K[i] * g;
  od;
  top := Remove(K);
  ConvertToMatrixRep(K, q);

  # the coefficients of w in the rows of the matrix with the semi-echelon
  # form T, or fail
  solve := function(T, w)
    local c, col, k;
    w := ShallowCopy(w);
    c := ListWithIdenticalEntries(Length(T.vectors), zero);
    for col in [1 .. d] do
      k := T.heads[col];
      if k > 0 and not IsZero(w[col]) then
        c[k] := w[col];
        AddRowVector(w, T.vectors[k], -c[k]);
      fi;
    od;
    if not IsZero(w) then
      return fail;
    fi;
    ConvertToVectorRep(c, q);
    return c * T.coeffs;
  end;

  # a[j+1] = a_j, and f = sum_j phi[j+1] e g^j: two systems, which cost
  # less than the inverse of K
  T := SemiEchelonMatTransformation(K);
  if Length(T.vectors) < d then
    return fail;
  fi;
  a := solve(T, top);
  a0 := a[1];
  phi := solve(T, fv);

  # s[o+k] for -N <= k < N + d, from the s[o+k] with 0 <= k < d
  o := N + 1;
  extend := function(mid)
    local s, k;
    s := Concatenation(ListWithIdenticalEntries(N, zero), mid,
                       ListWithIdenticalEntries(N, zero));
    ConvertToVectorRep(s, q);
    for k in [d .. N + d - 1] do
      s[o + k] := a * s{[o + k - d .. o + k - 1]};
    od;
    for k in [-1, -2 .. -N] do
      s[o + k] := (s[o + k + d]
                   - a{[2 .. d]} * s{[o + k + 1 .. o + k + d - 1]}) / a0;
    od;
    return s;
  end;
  E1 := extend(List(K, v -> v * c1));
  E2 := extend(List(K, v -> v * c2));
  alpha := List([1 .. N], i -> E1[o - i]);
  beta := List([1 .. N], i -> E2[o - i]);
  F1 := List([1 .. N], k -> phi * E1{[o + k .. o + k + d - 1]});
  F2 := List([1 .. N], k -> phi * E2{[o + k .. o + k + d - 1]});
  D0 := List([1 .. N], i -> alpha[i] * E2[o + i] + beta[i] * F2[i]);
  cand := Filtered([1 .. N], i -> not IsZero(D0[i]));
  res := rec( alpha := alpha, beta := beta,
              E1 := PlainListCopy(E1{[o + 1 .. o + N]}),
              E2 := PlainListCopy(E2{[o + 1 .. o + N]}),
              F1 := F1, F2 := F2, D0 := D0 );

  # the values of y_i at the e g^j, 0 <= j < d
  row := i -> beta[i] * E1{[o - i .. o + d - 1 - i]}
              - alpha[i] * E2{[o - i .. o + d - 1 - i]};

  # the values x of a functional at the e g^j from its values r at the
  # b_k = e g^(k-1) - sum_(j<k) a_(d-k+j) e g^(j-1)
  solveL := function(r)
    local x, k;
    x := ShallowCopy(r);
    ConvertToVectorRep(x, q);
    for k in [2 .. d] do
      x[k] := r[k] + a{[d - k + 2 .. d]} * x{[1 .. k - 1]};
    od;
    return x;
  end;
  # for w_R and w_2
  r := ListWithIdenticalEntries(d, zero);
  r[2] := one;
  xs := [solveL(Concatenation([zero], List([2 .. d], k -> -a[d - k + 2]))),
         solveL(r)];

  # w = lambda f + sum_i t_i y_i
  rows := Concatenation([E2{[o .. o + d - 1]}], List(cand, row));
  ConvertToMatrixRep(rows, q);
  T := SemiEchelonMatTransformation(rows);
  sols := List(xs, w -> solve(T, w));
  if fail in sols then
    return false;
  fi;

  res.lambda2 := phi * xs[2];
  for k in [1, 2] do
    sol := sols[k];
    res.(["R", "L"][k]) := rec( lambda := sol[1],
        terms := List(Filtered([1 .. Length(sol) - 1],
                               j -> not IsZero(sol[j + 1])),
                      j -> [cand[j], sol[j + 1]]) );
  od;

  # the b_k from the e g^j; plain lists, as Concatenation is slow for
  # compressed vectors
  a := -PlainListCopy(a);
  Lmat := List([1 .. d], k -> Concatenation(a{[d - k + 2 .. d]}, [one],
                                 ListWithIdenticalEntries(d - k, zero)));
  ConvertToMatrixRep(Lmat, q);
  res.basis := Lmat * K;
  return res;
end;

# The words of the GoingUp for the record <data> of
# RECOG.SL_GoingUpData: <F> are generators with memory standing for
# the standard generators of H = SL(2,q) and for g. Returns a record with
# the following components:
#  - `words`: the standard generators of SL(d,q) relative to `basis`
#  - `basis`: the b_i, for odd d with alternating signs, as a matrix
RECOG.SL_GoingUpWords := function(f, d, data, F)
  local q, p, one, id, gamma, RF, E, G, Gi, tfe, power, gip, gp, hwords,
        hword, transvection, R, L, c, cp, A, getA, top, U1, P, Lpower, U, D,
        basis, i;

  q := Size(f);
  p := Characteristic(f);
  one := One(f);
  gamma := Z(q);
  RF := RECOG.SL_RootElements(F{[1 .. 5]}, 2, f);
  E := {i, j, lambda} -> RECOG.SL_ElementaryMatrix(RF, i, j, lambda);
  id := RF.one;
  G := F[6];
  Gi := G^-1;
  # T(f, e)
  tfe := E(2, 1, one);

  # x^k for k > 0, kept in cache
  power := function(cache, x, k)
    if not IsBound(cache[k]) then
      cache[k] := x^k;
    fi;
    return cache[k];
  end;
  gip := [Gi];
  gp := [G];
  cp := [];

  # the transvection I + a (beta, -alpha)^T (alpha, beta) of H
  hwords := rec();
  hword := function(alpha, beta, a)
    local rho, mu, key, er;
    if IsZero(alpha) then
      return E(1, 2, a * beta^2);
    elif IsZero(beta) then
      return E(2, 1, -a * alpha^2);
    fi;
    rho := RECOG.SL_ElementaryMatrixCode(RF, 1, 2, beta / alpha);
    mu := RECOG.SL_ElementaryMatrixCode(RF, 2, 1, -a * alpha^2);
    key := Concatenation(String(rho[2]), "_", String(mu[2]));
    if not IsBound(hwords.(key)) then
      er := Concatenation("i", String(rho[2]));
      if not IsBound(hwords.(er)) then
        hwords.(er) := rho[1]^-1;
      fi;
      hwords.(key) := hwords.(er) * mu[1] * rho[1];
    fi;
    return hwords.(key);
  end;

  # T(lambda f + sum_j t_j y_(i_j), e) for target.terms = [[i_j, t_j]]: each
  # round is one product K, and leaves the terms with phi(p_i) = 0 to the
  # next round
  transvection := function(target)
    local res, count, todo, rest, seg, last, J, TB, TA, pair, i, t, D, idx;
    res := id;
    count := 0;
    todo := target.terms;
    while todo <> [] do
      rest := [];
      seg := fail;
      for pair in todo do
        i := pair[1];
        t := pair[2];
        if seg = fail then
          D := data.D0[i];
          J := [];
          TB := [];
          TA := [];
          seg := power(gip, Gi, i);
        else
          # phi(p_i) for phi = f + sum_j t_j y_j over the j of this round
          idx := i - J;
          D := data.D0[i]
               + data.alpha[i] * (TB * data.E1{idx} - TA * data.E2{idx})
               + data.beta[i] * (TB * data.F1{idx} - TA * data.F2{idx});
          if IsZero(D) then
            Add(rest, pair);
            continue;
          fi;
          seg := seg * power(gip, Gi, i - last);
        fi;
        seg := seg * hword(data.alpha[i], data.beta[i], -t / D);
        Add(J, i);
        Add(TB, t * data.beta[i]);
        Add(TA, t * data.alpha[i]);
        last := i;
      od;
      res := res * tfe^(seg * power(gp, G, last));
      count := count + 1;
      todo := rest;
    od;
    return E(2, 1, target.lambda - count * one) * res;
  end;

  R := transvection(data.R);
  L := transvection(data.L);
  c := G * R;

  # A[k] maps b_(k+1) to b_(k+1) + b_1: A[i+j] = [A[j]^(c^i), A[i]]
  A := [L];
  getA := function(k)
    local i;
    if not IsBound(A[k]) then
      i := QuoInt(k, 2);
      A[k] := Comm(getA(k - i)^power(cp, c, i), getA(i));
    fi;
    return A[k];
  end;
  # U1 maps b_1 to b_1 + b_2, as b_d c = (-1)^(d-1) b_1
  top := getA(d - 1);
  if IsEvenInt(d) then
    top := top^-1;
  fi;
  U1 := top^c;
  # P maps b_1 to b_2 and b_2 to -b_1
  P := U1 * L^-1 * U1;

  # T(a w_2, e), which maps b_2 to b_2 + a b_1: for h = diag(a, 1/a) in H,
  # L^h = T(a w_2 + lambda2 a (a - 1) f, e)
  Lpower := function(a)
    local k;
    if a in GF(p) then
      k := IntFFE(a);
      if 2 * k > p then
        k := k - p;
      fi;
      return L^k;
    fi;
    return L^(F[3]^LogFFE(a, gamma)) * E(2, 1, -data.lambda2 * a * (a - one));
  end;
  # b_1 -> b_1 + a b_2
  U := a -> Lpower(-a)^P;
  D := U(gamma) * Lpower(-gamma^-1) * U(gamma) * P^-1;

  if IsEvenInt(d) then
    return rec( words := [P, U1, D, c^2 * P^2, P^(c^2) * P^c * P],
                basis := data.basis );
  fi;
  basis := MutableCopyMat(data.basis);
  for i in [2, 4 .. d - 1] do
    basis[i] := -basis[i];
  od;
  return rec( words := [P^-1, U(-one), D, c^-1, id], basis := basis );
end;

# The GoingUp for SL: <G> is SL(d,q) with generators with memory,
# and <init> describes an embedded SL(2,q) as follows:
#  - `slp`: SLP in the generators of <G> for the standard generators of
#    SL(2,q), as in RECOG.ClassicalStandardGenerators, relative to bas
#  - `bas`: a d x d matrix whose last d-2 rows are fixed by that SL(2,q)
#  - `n`: 2
# Returns a record with the following components:
#  - `slp`: SLP in the generators of <G> for the standard generators of
#    SL(d,q) relative to bas
#  - `bas`: a basis of V, as a matrix
RECOG.SL_GoingUp := function(G, init)
  local f, d, q, bas, cols, N, F, sm, data, gm, g, word, res;

  f := DefaultFieldOfMatrixGroup(G);
  d := DimensionOfMatrixGroup(G);
  q := Size(f);
  bas := MutableCopyMat(init.bas);
  ConvertToMatrixRep(bas, f);
  # the functionals <.|e> and <.|f>
  cols := TransposedMat(bas^-1){[1, 2]};

  N := RECOG.SL_GoingUpPowers(d, q);
  F := GeneratorsWithMemory(ListWithIdenticalEntries(6, ()));
  # s - 1 on U for the standard generator s of H
  sm := RECOG.ClassicalStandardGenerators("SL", 2, f).s;
  sm := sm - One(sm);
  data := false;
  repeat
    if data = fail and IsIdenticalObj(word, F[6]) then
      # If e is not cyclic for a random g, g s is tried once: it costs
      # O(d^2) and one node, as s - 1 vanishes on T and has its image in
      # U, where a random element costs several products of matrices. A
      # subspace containing U which g leaves invariant is one of every
      # g h, h in H; then no g h is accepted, nor after a failed span
      # test. Otherwise g s or g s t is accepted nearly always, and the
      # second is not worth its orbit.
      g := g + (TransposedMat(List(cols, c -> g * c)) * sm) * bas{[1, 2]};
      ConvertToMatrixRep(g, q);
      word := F[6] * F[1];
    else
      gm := PseudoRandom(G);
      g := StripMemory(gm);
      word := F[6];
    fi;
    data := RECOG.SL_GoingUpData(f, d, g, bas[1], bas[2], cols[1], cols[2],
                                 N);
    if data = fail then
      Info(InfoRecog_ClassicalNatural, 3, "GoingUp: e is not cyclic");
    elif data = false then
      Info(InfoRecog_ClassicalNatural, 3, "GoingUp: span test failed");
    fi;
  until IsRecord(data);

  res := RECOG.SL_GoingUpWords(f, d, data,
             Concatenation(F{[1 .. 5]}, [word]));
  return rec( slp := CompositionOfStraightLinePrograms(SLPOfElms(res.words),
                         IntegratedStraightLineProgram(
                             [init.slp, SLPOfElms([gm])])),
              bas := res.basis );
end;

#############################################################################
##
##  Elementary matrices of special linear groups as words in the standard
##  generators, for the GoingUp above. [EHNPR] is cited in ../GoingDown.gi.
##
##  Vectors are rows of coordinates relative to a basis (v_1, ..., v_d),
##  and <x|y> = x y^T is the standard scalar product, relative to which the
##  adjoint g^-* of g is the transposed inverse. E(i, j, lambda) denotes
##  the elementary matrix v_i -> v_i + lambda v_j, which is the
##  transvection T(lambda v_i, v_j): x -> x + <x|lambda v_i> v_j.
##
#############################################################################

# Elementary matrices of SL(<n>,q), q = Size(<f>), as words in the
# standard generators. <Y> are elements with memory standing for the
# standard generators of SL(n,q) relative to the basis, in the order of
# RECOG.ClassicalStandardGenerators; only their words are used, so they
# may be generators with memory of any group. RECOG.SL_ElementaryMatrix
# combines the words returned here.
# E(1, 2, gamma^(2k)) is t^(delta^-k), gamma = Z(q), and these gamma^(2k),
# 0 <= k < [GF(q):GF(p)], are a basis of GF(q) over GF(p); E(2, 1, lambda)
# is E(1, 2, -lambda)^s. The element c = s v (n odd) or s v x (n even) maps
# v_1 to -v_1 and permutes the lines <v_2>, ..., <v_n> in one cycle, so
# conjugating by its powers gives E(1, j, .) and E(j, 1, .); the others are
# commutators [E(i, 1, lambda), E(1, j, 1)] = E(i, j, lambda).
# This follows [EHNPR], 'Standard generators and stingray embeddings',
# with the words of 'Constructing the enlarged group', except for c:
# there c = v or v x cycles all of v_1, ..., v_n, and E(i, j, .) is a
# chain of commutators along the cycle; fixing <v_1> makes it a single
# commutator.
RECOG.SL_RootElements := function(Y, n, f)
  local s, t, delta, v, x, ext, gamma, res, std, c, cmat, h, images, j, k;

  s := Y[1];
  t := Y[2];
  delta := Y[3];
  v := Y[4];
  x := Y[5];
  ext := DegreeOverPrimeField(f);
  gamma := Z(Size(f));

  res := rec(
    f := f,
    Y := Y,
    one := s^0,
    basis := Basis(f, List([0 .. ext - 1], k -> gamma^(2 * k))),
    E12 := List([0 .. ext - 1], k -> t^(delta^-k)),
    conjugator := [],
    sign := [],
    words := List([1 .. n], i -> []),
  );
  res.E21 := List(res.E12, y -> (y^-1)^s);

  # conjugator[j] = c^k maps v_1 to +-v_1 and v_2 to +-v_j; for a signed
  # permutation matrix h, E(1, 2, lambda)^h = E(1, j, lambda * sign), with
  # sign the product of these two signs
  res.conjugator[2] := res.one;
  res.sign[2] := One(f);
  if n >= 3 then
    std := RECOG.ClassicalStandardGenerators("SL", n, f);
    if IsOddInt(n) then
      c := s * v;
      cmat := std.s * std.v;
    else
      c := s * v * x;
      cmat := std.s * std.v * std.x;
    fi;
    h := res.one;
    images := IdentityMat(n, f){[1, 2]};
    for k in [1 .. n - 2] do
      h := h * c;
      images := images * cmat;
      j := PositionNonZero(images[2]);
      res.conjugator[j] := h;
      res.sign[j] := images[2, j] * images[1, 1];
    od;
  fi;
  return res;
end;

# The elementary matrix E(<i>, <j>, <lambda>) of RECOG.SL_RootElements, as
# a word in R.Y, and the code of lambda, as RECOG.GoingUpRootWordCode
# returns them. R.words[i][j] is the table of RECOG.GoingUpRootTable for
# the E(i, j, b), b in R.basis.
RECOG.SL_ElementaryMatrixCode := function(R, i, j, lambda)
  local words, signed, y;

  if not IsBound(R.words[i][j]) then
    # E(1, 2, b)^(+-1)
    signed := function(y, sign)
      if IsOne(sign) then
        return y;
      fi;
      return y^-1;
    end;
    if i = 1 then
      words := List(R.E12, y -> signed(y, R.sign[j])^R.conjugator[j]);
    elif j = 1 then
      words := List(R.E21, y -> signed(y, R.sign[i])^R.conjugator[i]);
    else
      # R.basis starts with 1
      y := RECOG.SL_ElementaryMatrix(R, 1, j, One(R.f));
      words := List([1 .. Length(R.E12)], k -> Comm(
          RECOG.SL_ElementaryMatrix(R, i, 1, BasisVectors(R.basis)[k]), y));
    fi;
    R.words[i][j] := RECOG.GoingUpRootTable(words);
  fi;
  return RECOG.GoingUpRootWordCode(R.words[i][j], R.basis, lambda, R.one);
end;

# The word of RECOG.SL_ElementaryMatrixCode
RECOG.SL_ElementaryMatrix := {R, i, j, lambda} ->
    RECOG.SL_ElementaryMatrixCode(R, i, j, lambda)[1];

# A word for the matrix <M> in SL(n,q), as a product of the elementary
# matrices E(i, j, lambda) = <E>(i, j, lambda), which may be words in
# anything; <one> is the identity among them. Row reduction of M^-1 by
# adding multiples of rows only: each row operation multiplies by an
# elementary matrix from the left, and their product is M. Clearing below
# the diagonal first and above it last keeps rows sparse: a signed
# permutation matrix takes O(n) row operations, instead of O(n^2) when
# each column is cleared completely at once.
RECOG.SL_ExpressByElementary := function(M, E, one)
  local n, X, word, rowOp, i, pos, j;

  n := NrRows(M);
  X := MutableCopyMat(M^-1);
  word := one;
  # row i := row i + lambda * row j
  rowOp := function(i, j, lambda)
    AddMatrixRows(X, i, j, lambda);
    word := E(i, j, lambda) * word;
  end;

  for i in [1 .. n] do
    if not IsOne(X[i, i]) then
      pos := First([i + 1 .. n], k -> not IsZero(X[k, i]));
      if pos = fail then
        # then X[i,i] is the only nonzero entry of column i in rows >= i
        pos := i + 1;
        rowOp(pos, i, One(X[i, i]));
      fi;
      rowOp(i, pos, (1 - X[i, i]) / X[pos, i]);
    fi;
    for j in [i + 1 .. n] do
      if not IsZero(X[j, i]) then
        rowOp(j, i, -X[j, i]);
      fi;
    od;
  od;

  # X is upper unitriangular; row i is v_i once the columns after i are
  # cleared
  for i in [n, n - 1 .. 2] do
    for j in [1 .. i - 1] do
      if not IsZero(X[j, i]) then
        rowOp(j, i, -X[j, i]);
      fi;
    od;
  od;
  return word;
end;

RECOG.SLn_UpStep := function(w)
  # w has components:
  #   d       : size of big SL
  #   n       : size of small SL
  #   slnstdf : fakegens for SL_n standard generators
  #   bas     : current base change, first n vectors are where SL_n acts
  #             rest of vecs are invariant under SL_n
  #   basi    : current inverse of bas
  #   sld     : original group with memory generators, PseudoRandom
  #             delivers random elements
  #   sldf    : fake generators to keep track of what we are doing
  #   f       : field
  # The following are filled in automatically if not already there:
  #   p       : characteristic
  #   ext     : q=p^ext
  #   One     : One(slnstdf[1])
  #   can     : CanonicalBasis(f)
  #   canb    : BasisVectors(can)
  #   transh  : fakegens for the "horizontal" transvections n,i for 1<=i<=n-1
  #             entries can be unbound in which case they are made from slnstdf
  #   transv  : fakegens for the "vertical" transvections i,n for 1<=i<=n-1
  #             entries can be unbound in which case they are made from slnstdf
  #
  # We keep the following invariants (going from n -> n':=2n-1)
  #   bas, basi is a base change to the target base
  #   slnstdf are SLPs to reach standard generators of SL_n from the
  #       generators of sld
  local DoColOp_n,DoRowOp_n,FixSLn,Fixc,MB,Vn,Vnc,aimdim,c,c1,c1f,cf,cfi,
        ci,cii,coeffs,flag,i,id,int1,int3,j,k,lambda,list,mat,newbas,newbasf,
        newbasfi,newbasi,newdim,newpart,perm,pivots,pivots2,pos,pow,s,sf,
        slp,std,sum1,tf,trans,transd,transr,v,vals,zerovec;

  Info(InfoRecog_ClassicalNatural,2,"  SL_n GoingUp: degree ",w.n," -> ",
       Minimum(2*w.n-1,w.d));

  # Before we begin, we upgrade the data structure with a few internal
  # things:

  if not IsBound(w.can) then w.can := CanonicalBasis(w.f); fi;
  if not IsBound(w.canb) then w.canb := BasisVectors(w.can); fi;
  if not IsBound(w.One) then w.One := One(w.slnstdf[1]); fi;
  if not IsBound(w.transh) then w.transh := []; fi;
  if not IsBound(w.transv) then w.transv := []; fi;
  # Update our cache of *,n and n,* transvections because we need them
  # all over the place:
  std := RECOG.InitSLstd(w.f,w.n,
                         w.slnstdf{[1..w.ext]},
                         w.slnstdf{[w.ext+1..2*w.ext]},
                         w.slnstdf[2*w.ext+1],
                         w.slnstdf[2*w.ext+2]);
  for i in [1..w.n-1] do
      for k in [1..w.ext] do
          pos := (i-1)*w.ext + k;
          if not IsBound(w.transh[pos]) then
              RECOG.ResetSLstd(std);
              RECOG.DoColOp_SL(false,w.n,i,w.canb[k],std);
              w.transh[pos] := std.right;
          fi;
          if not IsBound(w.transv[pos]) then
              RECOG.ResetSLstd(std);
              RECOG.DoRowOp_SL(false,i,w.n,w.canb[k],std);
              w.transv[pos] := std.left;
          fi;
      od;
  od;
  Unbind(std);

  # Now we can define two helper functions:
  DoColOp_n := function(el,i,j,lambda,w)
    # This adds lambda times the i-th column to the j-th column.
    # Note that either i or j must be equal to n!
    local coeffs,k;
    coeffs := IntVecFFE(Coefficients(w.can,lambda));
    if i = w.n then
        for k in [1..w.ext] do
            if not IsZero(coeffs[k]) then
                el := el * w.transh[(j-1)*w.ext+k]^coeffs[k];
            fi;
        od;
    elif j = w.n then
        for k in [1..w.ext] do
            if not IsZero(coeffs[k]) then
                el := el * w.transv[(i-1)*w.ext+k]^coeffs[k];
            fi;
        od;
    else
        ErrorNoReturn("either i or j must be equal to n");
    fi;
    return el;
  end;
  DoRowOp_n := function(el,i,j,lambda,w)
    # This adds lambda times the j-th row to the i-th row.
    # Note that either i or j must be equal to n!
    local coeffs,k;
    coeffs := IntVecFFE(Coefficients(w.can,lambda));
    if j = w.n then
        for k in [1..w.ext] do
            if not IsZero(coeffs[k]) then
                el := w.transv[(i-1)*w.ext+k]^coeffs[k] * el;
            fi;
        od;
    elif i = w.n then
        for k in [1..w.ext] do
            if not IsZero(coeffs[k]) then
                el := w.transh[(j-1)*w.ext+k]^coeffs[k] * el;
            fi;
        od;
    else
        ErrorNoReturn("either i or j must be equal to n");
    fi;
    return el;
  end;

  # Here everything starts, some more preparations:

  # We compute exclusively in our basis, so we occasionally need an
  # identity matrix:
  id := IdentityMat(w.d,w.f);
  FixSLn := VectorSpace(w.f,id{[w.n+1..w.d]});
  Vn := VectorSpace(w.f,id{[1..w.n]});

  # First pick an element in SL_n with fixed space of dimension d-n+1:
  # We already have an SLP for an n-cycle: it is one of the std gens.
  # For n=2 we use a transvection for this purpose.
  if w.n > 2 then
      if IsOddInt(w.n) then
          s := id{Concatenation([w.n],[1..w.n-1],[w.n+1..w.d])};
          ConvertToMatrixRepNC(s,w.f);
          sf := w.slnstdf[2*w.ext+1];
      else
          ErrorNoReturn("this program only works for odd n or n=2");
      fi;
  else
      # A transvection fixes a line of V_2, as required:
      s := MutableCopyMat(id);
      s[1,2] := One(w.f);
      sf := w.slnstdf[1];
  fi;

  # Find a good random element:
  w.count := 0;
  aimdim := Minimum(2*w.n-1,w.d);
  newdim := aimdim - w.n;
  while true do   # will be left by break
      while true do    # will be left by break
          if InfoLevel(InfoRecog_ClassicalNatural) >= 3 then Print(".\c"); fi;
          w.count := w.count + 1;
          c1 := PseudoRandom(w.sld);
          slp := SLPOfElm(c1);
          c1f := ResultOfStraightLineProgram(slp,w.sldf);
          # Do the base change into our basis:
          c1 := w.bas * c1 * w.basi;
          c := s^c1;
          cf := sf^c1f;
          cfi := cf^-1;
          # Now check that Vn + Vn*s^c1 has dimension 2n-1:
          Vnc := VectorSpace(w.f,c{[1..w.n]});
          sum1 := ClosureLeftModule(Vn,Vnc);
          if Dimension(sum1) = aimdim then
              Fixc := VectorSpace(w.f,RECOG.FixspaceMat(c));
              int1 := Intersection(Fixc,Vn);
              for i in [1..Dimension(int1)] do
                  v := Basis(int1)[i];
                  if not IsZero(v[w.n]) then break; fi;
              od;
              if IsZero(v[w.n]) then
                  Info(InfoRecog_ClassicalNatural,3,"    SL_n GoingUp: fixed vector has n-th coordinate 0, retry");
                  continue;
              fi;
              v := v / v[w.n];   # normalize to 1 in position n
              Assert(1,v*c=v);
              ci := c^-1;
              break;
          fi;
      od;

      # Now we found our aimdim-dimensional space W. Since SL_n
      # has a d-n-dimensional fixed space W_{d-n} and W contains a complement
      # of that fixed space, the intersection of W and W_{d-n} has dimension
      # newdim.

      # Change basis:
      newpart := ExtractSubMatrix(c,[1..w.n-1],[1..w.d]);
      # Clean out the first n entries to go to the fixed space of SL_n:
      zerovec := Zero(newpart[1]);
      for i in [1..w.n-1] do
          CopySubVector(zerovec,newpart[i],[1..w.n],[1..w.n]);
      od;
      MB := MutableBasis(w.f,[],zerovec);
      i := 1;
      pivots := EmptyPlist(newdim);
      while i <= Length(newpart) and NrBasisVectors(MB) < newdim do
          if CloseMutableBasis(MB,newpart[i]) then
              Add(pivots,i);
          fi;
          i := i + 1;
      od;
      newpart := newpart{pivots};
      newbas := Concatenation(id{[1..w.n-1]},[v],newpart);
      if 2*w.n-1 < w.d then
          int3 := Intersection(FixSLn,Fixc);
          if Dimension(int3) <> w.d-2*w.n+1 then
              Info(InfoRecog_ClassicalNatural,3,"    SL_n GoingUp: FixSLn \\cap Fixc has the wrong dimension, retry");
              continue;
          fi;
          Append(newbas,BasisVectors(Basis(int3)));
      fi;
      ConvertToMatrixRep(newbas,w.f);
      newbasi := newbas^-1;
      if newbasi = fail then
          Info(InfoRecog_ClassicalNatural,3,"    SL_n GoingUp: new basis is singular, retry");
          continue;
      fi;
      ci := newbas * ci * newbasi;
      cii := ExtractSubMatrix(ci,[w.n+1..aimdim],[1..w.n-1]);
      ConvertToMatrixRep(cii,w.f);
      cii := TransposedMat(cii);
      # The rows of cii are now what used to be the columns,
      # their length is newdim, we need to span the full newdim-dimensional
      # row space and need to remember how:
      zerovec := Zero(cii[1]);
      MB := MutableBasis(w.f,[],zerovec);
      i := 1;
      pivots2 := EmptyPlist(newdim);
      while i <= Length(cii) and NrBasisVectors(MB) < newdim do
          if CloseMutableBasis(MB,cii[i]) then
              Add(pivots2,i);
          fi;
          i := i + 1;
      od;
      if Length(pivots2) = newdim then
          cii := cii{pivots2}^-1;
          ConvertToMatrixRep(cii,w.f);
          c := newbas * c * newbasi;
          w.bas := newbas * w.bas;
          w.basi := w.basi * newbasi;
          break;
      fi;
      Info(InfoRecog_ClassicalNatural,3,"    SL_n GoingUp: no nice bottom, retry");
      # Otherwise simply try again
  od;
  Info(InfoRecog_ClassicalNatural,2,"  SL_n GoingUp: found c, tries: ",w.count);
  # Now SL_n has to be repaired according to the base change newbas:

  # Now write this matrix newbas as an SLP in the standard generators
  # of our SL_n. Then we know which generators to take for our new
  # standard generators, namely newbas^-1 * std * newbas.
  newbasf := w.One;
  for i in [1..w.n-1] do
      if not IsZero(v[i]) then
          newbasf := DoColOp_n(newbasf,w.n,i,v[i],w);
      fi;
  od;
  newbasfi := newbasf^-1;
  w.slnstdf := List(w.slnstdf,x->newbasfi * x * newbasf);
  # Now update caches:
  w.transh := List(w.transh,x->newbasfi * x * newbasf);
  w.transv := List(w.transv,x->newbasfi * x * newbasf);

  # Now consider the transvections t_i:
  # t_i : w.bas[j] -> w.bas[j]        for j <> i and
  # t_i : w.bas[i] -> w.bas[i] + ww
  # We want to modify (t_i)^c such that it fixes w.bas{[1..w.n]}:
  trans := [];
  for i in pivots2 do
      # This does t_i
      for lambda in w.canb do
          # This does t_i : v_j -> v_j + lambda * v_n
          tf := w.One;
          tf := DoRowOp_n(tf,i,w.n,lambda,w);
          # Now conjugate with c:
          tf := cfi*tf*cf;
          # Now cleanup in column n above row n, the entries there
          # are lambda times the stuff in column i of ci:
          for j in [1..w.n-1] do
              tf := DoRowOp_n(tf,j,w.n,-ci[j,i]*lambda,w);
          od;
          Add(trans,tf);
      od;
  od;

  # Now put together the clean ones by our knowledge of c^-1:
  transd := [];
  for i in [1..Length(pivots2)] do
      for lambda in w.canb do
          tf := w.One;
          vals := BlownUpVector(w.can,cii[i]*lambda);
          for j in [1..w.ext * newdim] do
              pow := IntFFE(vals[j]);
              if not IsZero(pow) then
                  tf := tf * trans[j]^pow;
              fi;
          od;
          Add(transd,tf);
      od;
  od;
  Unbind(trans);

  # Now to the "horizontal" transvections, first create them as SLPs:
  transr := [];
  for i in pivots do
      # This does u_i : v_i -> v_i + v_n
      tf := w.One;
      tf := DoColOp_n(tf,w.n,i,One(w.f),w);
      # Now conjugate with c:
      tf := cfi*tf*cf;
      # Now cleanup in rows above row n:
      for j in [1..w.n-1] do
          tf := DoRowOp_n(tf,j,w.n,-ci[j,w.n],w);
      od;

      # Now cleanup in rows below row n:
      for j in [1..newdim] do
          coeffs := IntVecFFE(Coefficients(w.can,-ci[w.n+j,w.n]));
          for k in [1..w.ext] do
              if not IsZero(coeffs[k]) then
                  tf := transd[(j-1)*w.ext + k]^coeffs[k] * tf;
              fi;
          od;
      od;

      # Now cleanup column n above row n:
      for j in [1..w.n-1] do
          tf := DoColOp_n(tf,j,w.n,ci[j,w.n],w);
      od;

      # Now cleanup row n left of column n:
      for j in [1..w.n-1] do
          tf := DoRowOp_n(tf,w.n,j,-c[i,j],w);
      od;

      # Now cleanup column n below row n:
      for j in [1..newdim] do
          coeffs := IntVecFFE(Coefficients(w.can,ci[w.n+j,w.n]));
          for k in [1..w.ext] do
              if not IsZero(coeffs[k]) then
                  tf := tf * transd[(j-1)*w.ext + k]^coeffs[k];
              fi;
          od;
      od;
      Add(transr,tf);
  od;

  # From here on we distinguish three cases:
  #   * w.n = 2
  #   * we finish off the constructive recognition
  #   * we have to do another step as the next thing
  if w.n = 2 then
      w.slnstdf[2*w.ext+2] := transd[1]*transr[1]^-1*transd[1];
      w.slnstdf[2*w.ext+1] := w.transh[1]*w.transv[1]^-1*w.transh[1]
                              *w.slnstdf[2*w.ext+2];
      Unbind(w.transh);
      Unbind(w.transv);
      w.n := 3;
      return w;
  fi;
  # We can finish off:
  if aimdim = w.d then
      # In this case we just finish off and do not bother with
      # the transvections, we will only need the standard gens:
      # Now put together the (newdim+1)-cycle:
      # n+newdim -> n+newdim-1 -> ... -> n+1 -> n -> n+newdim
      flag := false;
      s := w.One;
      for i in [1..newdim] do
          if flag then
              # Make [[0,-1],[1,0]] in coordinates w.n and w.n+i:
              tf:=transd[(i-1)*w.ext+1]*transr[i]^-1*transd[(i-1)*w.ext+1];
          else
              # Make [[0,1],[-1,0]] in coordinates w.n and w.n+i:
              tf:=transd[(i-1)*w.ext+1]^-1*transr[i]*transd[(i-1)*w.ext+1]^-1;
          fi;
          s := s * tf;
          flag := not flag;
      od;

      # Finally put together the new 2n-1-cycle and 2n-2-cycle:
      s := s^-1;
      w.slnstdf[2*w.ext+1] := w.slnstdf[2*w.ext+1] * s;
      w.slnstdf[2*w.ext+2] := w.slnstdf[2*w.ext+2] * s;
      Unbind(w.transv);
      Unbind(w.transh);
      w.n := aimdim;
      return w;
  fi;

  # Otherwise we do want to go on as the next thing, so we want to
  # keep our transvections. This is easily done if we change the
  # basis one more time. Note that we know that n is odd here!

  # Put together the n-cycle:
  # 2n-1 -> 2n-2 -> ... -> n+1 -> n -> 2n-1
  flag := false;
  s := w.One;
  for i in [w.n-1,w.n-2..1] do
      if flag then
          # Make [[0,-1],[1,0]] in coordinates w.n and w.n+i:
          tf := transd[(i-1)*w.ext+1]*transr[i]^-1*transd[(i-1)*w.ext+1];
      else
          # Make [[0,1],[-1,0]] in coordinates w.n and w.n+i:
          tf := transd[(i-1)*w.ext+1]^-1*transr[i]*transd[(i-1)*w.ext+1]^-1;
      fi;
      s := s * tf;
      flag := not flag;
  od;

  # Finally put together the new 2n-1-cycle and 2n-2-cycle:
  w.slnstdf[2*w.ext+1] := s * w.slnstdf[2*w.ext+1];
  w.slnstdf[2*w.ext+2] := s * w.slnstdf[2*w.ext+2];

  list := Concatenation([1..w.n-1],[w.n+1..2*w.n-1],[w.n],[2*w.n..w.d]);
  perm := PermList(list);
  mat := PermutationMat(perm^-1,w.d,w.f);
  ConvertToMatrixRep(mat,w.f);
  w.bas := w.bas{list};
  ConvertToMatrixRep(w.bas,w.f);
  w.basi := w.basi*mat;

  # Now add the new transvections:
  for i in [1..w.n-1] do
      w.transh[w.ext*(w.n-1)+w.ext*(i-1)+1] := transr[i];
  od;
  Append(w.transv,transd);
  w.n := 2*w.n-1;
  return w;
end;
