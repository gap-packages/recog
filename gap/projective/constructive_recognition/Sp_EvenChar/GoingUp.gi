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
##  The GoingUp for symplectic groups in even characteristic, from
##  Omega^+(6,q) to Sp(d,q) in one step, after that for q odd (see
##  ../Sp_OddChar/GoingUp.gi).
##
##  Vectors are rows and d = 2m. The first six descent vectors are a
##  standard basis of U = <e_1, f_1, ..., e_3, f_3>, the rest span T = U^perp.
##  The symplectic form beta is normalized by beta(e_1, f_1) = 1. Let theta
##  have polar form beta and restrict to the standard quadratic form on U.
##  Then H = Omega(U, theta) fixes T pointwise. Put e = e_1. For w in e^perp,
##
##      R(w, lambda): x -> x + beta(x, e) w + beta(x, w) e
##                           + lambda beta(x, e) e
##
##  is an isometry. These are the elements of Q, the unipotent radical of
##  the stabiliser of <e>, which is elementary abelian: with a formal
##  vector r, E(w + a r) = R(w, a^2 + theta(w)) is an isomorphism from
##  (e^perp / <e>) + <r> to Q. The Siegel elements of H with centre e are
##  the E(y), y in U, and the transvections T(e, a^2) are the E(a r). For
##  an isometry k fixing e, E(w + a r)^k = E(w k + (a + l_k(w)) r), where
##  l_k(x)^2 = theta(x) + theta(x k) defines a linear form l_k. For a random
##  g in G = Sp(V):
##
##   1. Elements of Q. Let P_i be the projection of e g^-i to U along T,
##      and p_i a singular vector of U orthogonal to P_i. The elements of
##      H^(g^i) fixing e are the k = g^-i h g^i with h in H fixing P_i, and
##      for w in e^perp and A the projection of w g^-i to U,
##      w k = w + (A h - A) g^i. For D in L_i = U meet <P_i, p_i>^perp, the
##      Siegel element h = rho(p_i, D/a), a = beta(A, p_i), maps A to A + D
##      if a <> 0 and theta(A + D) = theta(A); for D in <p_i> these
##      exclude each other. So the target w + a r is written as
##      y + sum_i D_i (g^i + l_(g^i)(D_i) r) with y in U and D_i in a
##      complement of <p_i> in L_i, i <= N, by linear algebra on the
##      values beta(e g^j, .), 0 <= j < d, and the coefficient of r. The
##      steps (i, D_i) are then applied to E(0) one after the other by
##      conjugation; where a step fails one of the two conditions, an
##      element E(s) of H, s in <e_2, f_2, e_3, f_3>, is multiplied in
##      before it, with s chosen by linear algebra so that this step and up
##      to three after it hold. s only changes the part in U, which E(y')
##      then corrects. A step for which no s works is postponed, and if
##      only such steps are left, a helper step is applied before and after
##      them. This gives the transvection T(e, 1) = E(r), as H has none.
##      Then <H, T(e, 1)> = Sp(U), and the other elements of Q are built
##      over it: Q is the group of the R(w, lambda), conjugation keeps
##      lambda, R(v, lambda) R(s, 0) = R(v + s, lambda + beta(v, s)), and
##      for D in L_i the element R(D/a, beta(A, D)/a^2) for p_i instead of
##      e fixes P_i and maps A to A + D if a <> 0. So D_i runs through all
##      of L_i, and E(s) is only needed where a = 0.
##   2. e must be cyclic for g; the beta(e, e g^k), 0 < k <= d, decide
##      that and give the characteristic polynomial chi of g.
##      RECOG.Form_IsotropicKrylovPolynomial gives e' = e p(g) with
##      beta(e', e' g^j) = 0 for 0 <= j < m, also if chi has repeated
##      factors; such an e' need not exist if (x + 1)^4 divides chi. It is
##      replaced by the first e' g^k with beta(e' g^k, e) <> 0, scaled so
##      that this is 1. Then z = s s' R(e' + f_1, beta(f_1, e')) maps e to
##      e', as s s' in H swaps e and f_1.
##   3. chi = sum_k chi_k x^k is self-reciprocal. Let kappa =
##      beta(e', e' g^m) and R' = R(w', chi_m/kappa) for e' instead of e,
##      with w' = sum_(0<l<m) chi_(m+l) e' g^l / kappa. Then c' = g R' is
##      the cycle b'_1 -> ... -> b'_d -> b'_1 on b'_i = e' c'^(i-1), where
##      beta(b'_i, b'_(m+i)) = kappa and beta(b'_i, b'_j) = 0 for
##      |i - j| <> m: b'_i = e' g^(i-1) for i <= m, and
##      b'_(m+1+k) = b'_(m+k) g + chi_(m+k) e' for 0 < k < m. So
##      c = z c' z^-1 = z g z^-1 R, with R = z R' z^-1 in Q, is that cycle
##      on b_i = b'_i z^-1, b_1 = e.
##   4. The standard generators relative to (b_1, b_(m+1)/kappa, b_2,
##      b_(m+2)/kappa, ...): T(e, .) and T(b_(m+1), .) = T(e, .)^(c^m)
##      generate Sp(2,q) on the first pair, which gives s, t, delta and
##      w: b_1 -> b_(m+1) -> b_1, and v = c w^-1. For w0 one of e_2, ...,
##      f_3 with beta(w0, b_2) <> 0, k = T(b_2, 1/beta(w0, b_2)) maps w0 to
##      w0 + b_2, so x = R(b_2, 0) is E(w0) E(w0)^k times a transvection
##      T(e, .), and u is a word in s, s^v and x.
##
##  So three elements of Q are needed: T(e, 1), R(w_z, beta(f_1, e')) for
##  z, and R. If g fails, g h is tried next, for h in H.
##
#############################################################################

# A power g^i is left out if P_2 <> 0 = P_3 = ... = P_6, for about
# (q - 1)/q^5 of the powers; the systems below get twice that many more
# powers, else at q = 2 and d = 1000 the span test fails for most g
RECOG.Sp_EvenGoingUpLeftOut := {n, q} -> QuoInt(2 * n * (q - 1), q^5) + 2;

# The number N of powers g^i which the GoingUp for Sp(<d>,<q>), q
# even, tries: each gives three vectors, U five, and d independent ones
# are needed
RECOG.Sp_EvenGoingUpPowers := function(d, q)
  local n;
  n := QuoInt(d, 3) + 6;
  return n + RECOG.Sp_EvenGoingUpLeftOut(n, q);
end;

# The number of powers for R(w_z, l_z) and R, built over Sp(6,q): each
# gives four vectors
RECOG.Sp_EvenGoingUpSp6Powers := function(d, q)
  local n;
  n := QuoInt(d, 4) + 6;
  return n + RECOG.Sp_EvenGoingUpLeftOut(n, q);
end;

# The number of helper steps which RECOG.Sp_EvenGoingUpData puts in
# per element of Q before it gives up on g; with 6, "no injection found"
# rejected 7 of 42 g at q = 2, d = 1000
RECOG.Sp_EvenGoingUpHelpers := 12;

# The linear algebra of the GoingUp for the element <g> of
# Sp(<d>,q), q = Size(<f>) even: the first six rows of <B> are a standard
# basis of U and the rest span its orthogonal complement,
# <Bi> is its inverse, and the i <= <N> are tried. Returns a string
# saying why g is of no use, or a record with the following components:
#  - `basis`: the new standard basis, as a matrix
#  - `kappa`: kappa
#  - `maps`: for each power i, fail if p_i = e, else [kind, j, c] for the
#    root element b_i = kind(j, c) of H, an involution with e b_i = p_i
#  - `T`: for E(r), a record with the list `items` of the factors in
#    order, ["inject", s] for E(s) and ["step", i, y] for the conjugation
#    by g^-i b_i E(y) b_i g^i, and the vector `rem` in U of the last factor
#    E(rem)
#  - `Z`, `R`: the same for R(w_z, l_z) and R, with [y, lambda] for
#    R(y, lambda) in place of y
#  - `x`: a record with the kind "See" or "Mj1" and the index j of the
#    root element E(w0) of H, and `b` = beta(w0, b_2); or, if that is 0
#    for all four w0, with `a` = beta(w0, b_(m+2))/kappa, see
#    RECOG.Sp_EvenGoingUpWords
RECOG.Sp_EvenGoingUpData := function(f, d, g, B, Bi, N)
  local q, zero, one, m, Q, H, J6, id6, e1, form, form6, theta6, sqrt,
        K, i, top, BiU, seq, co, chi, x, Kinv, a, a0, o, extend, S, pc, k,
        val, vec, ppol, epp, eppB, yB, kappa, diagonals, th, sig, phi, Lg, acc,
        lam, wz, lz, applyZinv, wR, targets, P, blocks, block, rowOf,
        maps, pvec, bmat, kinds, kk, c, p, L, rows, where, D, solve,
        orbitCoords, helper, plan, res, name, bp, x1, x2, x3, x4, bt, wzo,
        y1, y3, y4, basis, b2, cand, t, rows6, where6, helper6, solve6,
        plan6, solver, stepsOf, projection, toOrbit, pairings;

  q := Size(f);
  zero := Zero(f);
  one := One(f);
  m := d / 2;
  J6 := RECOG.ClassicalStandardForm("Sp", 6, f);
  id6 := IdentityMat(6, f);
  e1 := IdentityMat(d, f)[1];
  form6 := {v, w} -> v * J6 * w;
  theta6 := v -> v{[1, 3, 5]} * v{[2, 4, 6]};
  sqrt := y -> RECOG.SqrtFFE2(y, q);

  # K[k+1] = e g^k
  K := [B[1]];
  for i in [1 .. d] do
    K[i + 1] := K[i] * g;
  od;
  top := Remove(K);
  ConvertToMatrixRep(K, q);

  # phi_k = beta(e, e g^k) is the coordinate of e g^k at f_1; e is cyclic
  # iff these satisfy no linear recurrence of order less than d (see
  # RECOG.Sp_GoingUpData)
  BiU := TransposedMat(Bi){[1 .. 6]};
  seq := List(K, v -> v * BiU[2]);
  Add(seq, top * BiU[2]);
  co := RECOG.MinimalPolynomialOfSequence(f,
            Concatenation(Reversed(seq{[2 .. d]}), seq));
  if Length(co) <= d then
    return "e is not cyclic";
  fi;
  chi := UnivariatePolynomial(f, co);
  pc := RECOG.Form_IsotropicKrylovPolynomial(seq, f, chi, "Sp");
  if pc = fail then
    return "no isotropic orbit";
  fi;
  x := IndeterminateOfUnivariateRationalFunction(chi);
  Kinv := Inverse(K);
  a := -co{[1 .. d]};
  ConvertToVectorRep(a, q);
  a0 := a[1];

  # S[l][o+k] is the l-th coordinate of e g^k, -N <= k < N + d, from those
  # with 0 <= k < d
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
  S := List(BiU, c -> extend(List(K, v -> v * c)));

  # e' = e p(g) g^k / val, for the least k with beta(e p(g) g^k, e) <> 0
  pc := Concatenation(pc, ListWithIdenticalEntries(d - Length(pc), zero));
  k := -1;
  repeat
    k := k + 1;
    val := pc * S[2]{[o + k .. o + k + d - 1]};
  until not IsZero(val) or k = N;
  if IsZero(val) then
    return "no isotropic orbit";
  fi;
  # the vector e r(g) for a polynomial r of degree less than d
  vec := function(r)
    local c;
    c := ShallowCopy(CoefficientsOfUnivariatePolynomial(r));
    Append(c, ListWithIdenticalEntries(d - Length(c), zero));
    ConvertToVectorRep(c, q);
    return c * K;
  end;
  # In the cyclic basis H[i,j] = beta(e, e g^(j-i)). Its strict upper
  # triangle Q represents a quadratic form vanishing on that basis.
  diagonals := Concatenation(ListWithIdenticalEntries(d - 1, zero), seq);
  ConvertToVectorRep(diagonals, q);
  Q := List([d, d - 1 .. 1], i -> diagonals{[i .. i + d - 1]});
  ConvertToMatrixRep(Q, q);
  H := Q + TransposedMat(Q);
  toOrbit := v -> v * B * Kinv;
  pairings := v -> H * toOrbit(v);
  form := {v, w} -> toOrbit(v) * pairings(w);

  ppol := (UnivariatePolynomial(f, pc) * x^k) mod chi / val;
  epp := vec(ppol);
  eppB := epp * Bi;
  yB := vec((ppol * x^m) mod chi) * Bi;
  kappa := form(yB, eppB);

  # Lg[i][l] = l_(g^i)(u_l) for the basis u_l of U, 1 <= i <= N. With
  # sig_t = l_g(e g^t), the terms of a linear recurrence, and u_l the
  # vector phi_l of coordinates relative to the e g^t,
  # l_g(u_l g^k) = sum_t phi_(l,t) sig_(t+k), and
  # l_(g^i) = sum_(k<i) l_g o g^k.
  # Add c^2 to Q, taking c(u_l) = sqrt(Q(u_l)) and c zero on U^perp.
  # Then theta agrees with theta6 on U. The entries of th are
  # sqrt(theta(e g^k)), including k = d, where e g^d has coordinates a.
  phi := List([1 .. 6], l -> B[l] * Kinv);
  c := List(phi, v -> sqrt(v * Q * v)) * BiU;
  th := K * c;
  Add(th, sqrt(a * Q * a) + top * c);
  sig := List([1 .. d], t -> th[t] + th[t + 1]);
  for t in [d + 1 .. d + N] do
    sig[t] := a * sig{[t - d .. t - 1]};
  od;
  ConvertToVectorRep(sig, q);
  Lg := [];
  acc := ListWithIdenticalEntries(6, zero);
  for i in [1 .. N] do
    lam := List(phi, v -> v * sig{[i .. i + d - 1]});
    acc := acc + lam;
    Lg[i] := acc;
  od;

  # z = s s' R(w_z, l_z), and v -> v z^-1 = v R(w_z, l_z) s s'
  wz := ShallowCopy(eppB);
  wz[2] := wz[2] + one;
  lz := eppB[1];
  applyZinv := function(v)
    local w;
    w := v + v[2] * wz;
    w[1] := w[1] + form(v, wz) + lz * v[2];
    return Permuted(w, (1, 2)(3, 4));
  end;

  # R = R(w' z^-1, chi_m/kappa)
  wR := applyZinv(vec((ppol * UnivariatePolynomial(f,
                               Concatenation([zero], co{[m + 2 .. d]})))
                      mod chi) * Bi / kappa);
  targets := rec( Z := [wz, lz], R := [wR, co[m + 1] / kappa],
                  T := [Zero(e1), one] );

  # blocks[N+1+k] is the matrix on U of the projection of u g^k to U,
  # -N <= k <= N
  P := List([1 .. N], i -> List(S, s -> s[o - i]));
  blocks := [];
  block := function(k)
    if not IsBound(blocks[N + 1 + k]) then
      blocks[N + 1 + k] := Concatenation([List(S, s -> s[o + k])],
          List(phi{[2 .. 6]},
               v -> List(S, s -> v * s{[o + k .. o + k + d - 1]})));
    fi;
    return blocks[N + 1 + k];
  end;

  # the values beta(e g^j, D g^i), 0 <= j < d, for D in U
  rowOf := function(i, D)
    local JD, r, l;
    JD := J6 * D;
    r := ZeroMutable(S[1]{[1 .. d]});
    for l in [1 .. 6] do
      if not IsZero(JD[l]) then
        AddRowVector(r, S[l]{[o - i .. o - i + d - 1]}, JD[l]);
      fi;
    od;
    return r;
  end;

  # p_i = e b_i, beta(p_i, P_i) = 0: b_i = 1 if beta(e, P_i) = 0, else
  # Sff(j, c): e -> e + c f_j or M1j(j, c): e -> e + c e_j
  maps := [];
  pvec := [];
  bmat := [];
  kinds := [["Sff", 2, 3, 4], ["M1j", 2, 4, 3], ["Sff", 3, 5, 6],
            ["M1j", 3, 6, 5]];
  for i in [1 .. N] do
    p := ShallowCopy(id6[1]);
    bmat[i] := id6;
    maps[i] := fail;
    if not IsZero(P[i][2]) then
      kk := First(kinds, y -> not IsZero(P[i][y[3]]));
      if kk = fail then
        pvec[i] := fail;
        continue;
      fi;
      c := P[i][2] / P[i][kk[3]];
      p[kk[4]] := c;
      maps[i] := [kk[1], kk[2], c];
      bmat[i] := MutableCopyMat(id6);
      bmat[i][1][kk[4]] := c;
      if kk[1] = "Sff" then
        bmat[i][2 * kk[2] - 1][2] := c;
      else
        bmat[i][2 * kk[2]][2] := c;
      fi;
    fi;
    pvec[i] := p;
  od;

  # the unknowns: e_1, e_2, f_2, e_3, f_3, then bases of the L_i; the
  # values at the e g^j and the coefficient of r
  rows := List([1, 3, 4, 5, 6],
               l -> Concatenation(rowOf(0, id6[l]), [zero]));
  where := [];
  helper := [];
  for i in [1 .. N] do
    if pvec[i] = fail then
      continue;
    fi;
    # a complement of <p_i> in L_i: no isometry fixing P_i maps A to
    # A + t p_i with beta(A, p_i) <> 0, as theta(A + t p_i) <> theta(A)
    L := SemiEchelonMat(Concatenation([pvec[i]],
             NullspaceMat(TransposedMat([J6 * P[i], J6 * pvec[i]])))).vectors;
    for D in L{[2 .. Length(L)]} do
      Add(rows, Concatenation(rowOf(i, D), [D * Lg[i]]));
      Add(where, [i, D]);
    od;
    if Length(helper) < RECOG.Sp_EvenGoingUpHelpers and Length(L) > 1
       then
      Add(helper, [i, L[2]]);
    fi;
  od;
  # the coefficients of w as a combination of <rows>, or fail
  solver := function(rows)
    local T;
    ConvertToMatrixRep(rows, q);
    T := SemiEchelonMatTransformation(rows);
    return function(w)
      local c, col, k;
      w := ShallowCopy(w);
      c := ListWithIdenticalEntries(Length(T.vectors), zero);
      for col in [1 .. Length(w)] do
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
  end;
  solve := solver(rows);
  orbitCoords := function(t)
    local w;
    w := Concatenation(pairings(t[1]), [t[2]]);
    ConvertToVectorRep(w, q);
    return w;
  end;

  # the steps (i, D) of the solution <sol> for the unknowns <where>, one
  # per power
  stepsOf := function(sol, where)
    local steps, k, last;
    steps := [];
    for k in [1 .. Length(where)] do
      if IsZero(sol[k + 5]) then
        continue;
      fi;
      last := Length(steps);
      if last > 0 and steps[last][1] = where[k][1] then
        steps[last][2] := steps[last][2] + sol[k + 5] * where[k][2];
      else
        Add(steps, [where[k][1], sol[k + 5] * where[k][2]]);
      fi;
    od;
    return steps;
  end;
  # the projection of v g^-i to U, for v the sum of the D g^k of the [k, D]
  # in <contrib> and <extra>
  projection := function(contrib, i, extra)
    local A, y;
    A := Zero(id6[1]);
    for y in contrib do
      A := A + y[2] * block(y[1] - i);
    od;
    for y in extra do
      A := A + y[2] * block(y[1] - i);
    od;
    return A;
  end;

  # the record for E(t[1] + t[2] r), or a string saying why there is none
  plan := function(t)
    local sol, steps, k, contrib, items, injected, realize, queue, stalled,
          helpers, i, D, A, cand, kmax, cols, rhs, c0, cp, A0, prev, u, ker,
          sigma, pts, s, rem;

    sol := solve(orbitCoords(t));
    if sol = fail then
      return "span test failed";
    fi;
    steps := stepsOf(sol, where);

    # contrib: the [k, v] for the summands v g^k of the vector reached
    contrib := [];
    items := [];
    injected := Zero(id6[1]);
    realize := function(i, D, A)
      Add(items, ["step", i, (D / form6(A, pvec[i])) * bmat[i]]);
      Add(contrib, [i, D]);
    end;

    # the steps in turn; one which fails even with an injection goes to
    # the end of the queue, as both conditions depend on the vector
    # reached. If none of those left can be taken, a helper step (i, D)
    # goes in front of them and again after them: twice D g^i is 0.
    queue := ShallowCopy(steps);
    stalled := 0;
    helpers := 0;
    while queue <> [] do
      i := queue[1][1];
      D := queue[1][2];
      A := projection(contrib, i, []);
      if not IsZero(form6(A, pvec[i]))
         and IsZero(form6(A, D) + theta6(D)) then
        realize(i, D, A);
        Remove(queue, 1);
        stalled := 0;
        continue;
      fi;

      # E(s) for the first kmax steps of the queue: with M the projections
      # of the e_2, ..., f_3 g^-i, the conditions are
      # beta(A + sigma M, D) = theta(D) and beta(A + sigma M, p_i) <> 0
      cand := fail;
      kmax := Minimum(4, Length(queue));
      while cand = fail and kmax > 0 do
        cols := [];
        rhs := [];
        c0 := [];
        cp := [];
        prev := [];
        for k in [1 .. kmax] do
          i := queue[k][1];
          D := queue[k][2];
          A0 := projection(contrib, i, prev);
          u := block(-i){[3 .. 6]};
          Add(cols, u * (J6 * D));
          Add(rhs, form6(A0, D) + theta6(D));
          Add(cp, u * (J6 * pvec[i]));
          Add(c0, form6(A0, pvec[i]));
          Add(prev, queue[k]);
        od;
        sigma := SolutionMat(TransposedMat(cols), rhs);
        if sigma <> fail then
          # all solutions if they are few, else a few of them
          ker := NullspaceMat(TransposedMat(cols));
          if ker = [] then
            pts := [sigma];
          elif q^Length(ker) <= 64 then
            pts := List(Cartesian(List(ker, y -> AsList(f))),
                        c -> sigma + c * ker);
          else
            pts := Concatenation([sigma], List(ker, y -> sigma + y),
                                 List(ker, y -> sigma + Z(q) * y));
          fi;
          cand := First(pts, y -> ForAll([1 .. kmax],
                                         k -> not IsZero(c0[k] + y * cp[k])));
        fi;
        kmax := kmax - 1;
      od;
      if cand = fail then
        if stalled >= Length(queue) then
          helpers := helpers + 1;
          if helpers > Length(helper) then
            return "no injection found";
          fi;
          queue := Concatenation([helper[helpers]], queue,
                                 [helper[helpers]]);
          stalled := 0;
          continue;
        fi;
        Add(queue, Remove(queue, 1));
        stalled := stalled + 1;
        continue;
      fi;
      s := Concatenation([zero, zero], cand);
      Add(items, ["inject", s]);
      Add(contrib, [0, s]);
      injected := injected + s;
      for k in [1 .. kmax + 1] do
        realize(queue[k][1], queue[k][2],
                projection(contrib, queue[k][1], []));
      od;
      queue := queue{[kmax + 2 .. Length(queue)]};
      stalled := 0;
    od;

    rem := sol{[1 .. 5]} * id6{[1, 3, 4, 5, 6]} - injected;
    Assert(1, Sum(steps, y -> Concatenation(rowOf(y[1], y[2]),
                                            [y[2] * Lg[y[1]]]),
                  Concatenation(rowOf(0, injected + rem), [zero]))
              = orbitCoords(t));
    return rec( items := items, rem := rem );
  end;

  # Over Sp(6,q) = <H, T(e, 1)> a step is R(D/a, beta(A, D)/a^2) for p_i
  # instead of e, with D in all of L_i, and only beta(A, p_i) <> 0 is
  # needed: the unknowns of the system for R(w, lambda)
  rows6 := List([1, 3, 4, 5, 6], l -> rowOf(0, id6[l]));
  where6 := [];
  helper6 := [];
  for i in [1 .. Minimum(N, RECOG.Sp_EvenGoingUpSp6Powers(d, q))] do
    if pvec[i] = fail then
      continue;
    fi;
    L := NullspaceMat(TransposedMat([J6 * P[i], J6 * pvec[i]]));
    for D in L do
      Add(rows6, rowOf(i, D));
      Add(where6, [i, D]);
    od;
    if Length(helper6) < RECOG.Sp_EvenGoingUpHelpers then
      Add(helper6, [i, L[1]]);
    fi;
  od;
  solve6 := solver(rows6);

  # the record for R(t[1], t[2]), or a string saying why there is none. The
  # element reached is R(v, lambda); a step changes v only, and an
  # injection R(s, 0) adds beta(v, s) to lambda.
  plan6 := function(t)
    local sol, steps, contrib, items, injected, lambda, realize, queue,
          stalled, helpers, i, A, kmax, cols, rhs, prev, k, cand, s, rem;

    sol := solve6(pairings(t[1]));
    if sol = fail then
      return "span test failed";
    fi;
    steps := stepsOf(sol, where6);
    contrib := [];
    items := [];
    injected := Zero(id6[1]);
    lambda := zero;
    realize := function(i, D, A)
      local a;
      a := form6(A, pvec[i]);
      Add(items, ["step", i, [(D / a) * bmat[i], form6(A, D) / a^2]]);
      Add(contrib, [i, D]);
    end;

    # as in plan, with R(s, 0) chosen so that beta(A, p_i) = 1 for the
    # first kmax steps
    queue := ShallowCopy(steps);
    stalled := 0;
    helpers := 0;
    while queue <> [] do
      i := queue[1][1];
      A := projection(contrib, i, []);
      if not IsZero(form6(A, pvec[i])) then
        realize(i, queue[1][2], A);
        Remove(queue, 1);
        stalled := 0;
        continue;
      fi;
      cand := fail;
      kmax := Minimum(4, Length(queue));
      while cand = fail and kmax > 0 do
        cols := [];
        rhs := [];
        prev := [];
        for k in [1 .. kmax] do
          i := queue[k][1];
          Add(cols, block(-i){[3 .. 6]} * (J6 * pvec[i]));
          Add(rhs, one - form6(projection(contrib, i, prev), pvec[i]));
          Add(prev, queue[k]);
        od;
        cand := SolutionMat(TransposedMat(cols), rhs);
        kmax := kmax - 1;
      od;
      if cand = fail then
        if stalled >= Length(queue) then
          helpers := helpers + 1;
          if helpers > Length(helper6) then
            return "no injection found";
          fi;
          queue := Concatenation([helper6[helpers]], queue,
                                 [helper6[helpers]]);
          stalled := 0;
          continue;
        fi;
        Add(queue, Remove(queue, 1));
        stalled := stalled + 1;
        continue;
      fi;
      s := Concatenation([zero, zero], cand);
      lambda := lambda + form6(projection(contrib, 0, []), s);
      Add(items, ["inject", [s, zero]]);
      Add(contrib, [0, s]);
      injected := injected + s;
      for k in [1 .. kmax + 1] do
        realize(queue[k][1], queue[k][2],
                projection(contrib, queue[k][1], []));
      od;
      queue := queue{[kmax + 2 .. Length(queue)]};
      stalled := 0;
    od;

    rem := sol{[1 .. 5]} * id6{[1, 3, 4, 5, 6]} - injected;
    Assert(1, Sum(steps, y -> rowOf(y[1], y[2]), rowOf(0, injected + rem))
              = pairings(t[1]));
    return rec( items := items,
                rem := [rem, t[2] + lambda
                             + form6(projection(contrib, 0, []), rem)] );
  end;

  res := rec( kappa := kappa, maps := maps );
  for name in ["T", "Z", "R"] do
    if name = "T" then
      res.(name) := plan(targets.(name));
    else
      res.(name) := plan6(targets.(name));
    fi;
    if IsString(res.(name)) then
      return res.(name);
    fi;
  od;

  # the b'_i
  bp := [epp];
  for i in [2 .. m] do
    bp[i] := bp[i - 1] * g;
  od;
  bp[m + 1] := bp[m] * g + co{[m + 1 .. d]} * bp;
  for k in [1 .. m - 1] do
    bp[m + 1 + k] := bp[m + k] * g + co[m + k + 1] * epp;
  od;
  ConvertToMatrixRep(bp, q);

  # b_i = b'_i z^-1: with the coordinates v_1, ..., v_4 of v at e_1, ...,
  # f_2, v R(w_z, l_z) = v + v_2 w_z + (beta(v, w_z) + l_z v_2) e, whose
  # coordinates y_1, ..., y_4 there are swapped in pairs by s s'
  x1 := bp * BiU[1];
  x2 := bp * BiU[2];
  x3 := bp * BiU[3];
  x4 := bp * BiU[4];
  bt := bp * (Kinv * pairings(wz));
  wzo := wz * B;
  y1 := x1 + wz[1] * x2 + bt + lz * x2;
  y3 := x3 + wz[3] * x2;
  y4 := x4 + wz[4] * x2;
  basis := [];
  for i in [1 .. d] do
    bp[i] := bp[i] + x2[i] * wzo + (bt[i] + lz * x2[i]) * B[1]
             + (y1[i] + x2[i]) * (B[1] + B[2])
             + (y3[i] + y4[i]) * (B[3] + B[4]);
  od;
  for i in [1 .. m] do
    basis[2 * i - 1] := bp[i];
    basis[2 * i] := bp[m + i] / kappa;
  od;
  ConvertToMatrixRep(basis, q);
  res.basis := basis;

  # beta(e_j, v) = v_(2j) and beta(f_j, v) = v_(2j-1)
  kinds := [["See", 2, 4], ["Mj1", 2, 3], ["See", 3, 6], ["Mj1", 3, 5]];
  b2 := basis[3] * Bi;
  cand := First(kinds, y -> not IsZero(b2[y[3]]));
  if cand <> fail then
    res.x := rec( kind := cand[1], j := cand[2], b := b2[cand[3]] );
    return res;
  fi;
  b2 := basis[4] * Bi;
  cand := First(kinds, y -> not IsZero(b2[y[3]]));
  if cand = fail then
    return "b_2 and b_(m+2) are orthogonal to e_2, ..., f_3";
  fi;
  res.x := rec( kind := cand[1], j := cand[2], a := b2[cand[3]] );
  return res;
end;

# The words of the GoingUp for the record <data> of
# RECOG.Sp_EvenGoingUpData: <F> are generators with memory standing
# for the standard generators of H = Omega^+(6,q) and for g. Returns the
# standard generators of Sp(d,q) relative to data.basis.
RECOG.Sp_EvenGoingUpWords := function(f, d, data, F)
  local q, one, m, gamma, ext, kappa, RF, id, G, Gi, powers, power, times,
        root, siegels, siegel, bword, xs, X, links, link, element,
        T0, Le, Lf, weyl, radical, z, c, cm, s, t, delta, v, w0, k, x, u;

  q := Size(f);
  one := One(f);
  m := d / 2;
  gamma := Z(q);
  ext := DegreeOverPrimeField(f);
  kappa := data.kappa;
  RF := RECOG.Omega_RootElements(F{[1 .. 7]}, 6, f);
  id := RF.one;
  G := F[8];
  Gi := G^-1;

  # g^k for k <> 0, kept
  powers := rec( pos := [G], neg := [Gi] );
  power := function(k)
    local cache, x;
    if k = 0 then
      return id;
    fi;
    cache := powers.pos;
    x := G;
    if k < 0 then
      cache := powers.neg;
      x := Gi;
      k := -k;
    fi;
    if not IsBound(cache[k]) then
      cache[k] := x^k;
    fi;
    return cache[k];
  end;

  # the product of the words in <list> other than id
  times := function(list)
    local res, y;
    res := id;
    for y in list do
      if IsIdenticalObj(res, id) then
        res := y;
      elif not IsIdenticalObj(y, id) then
        res := res * y;
      fi;
    od;
    return res;
  end;

  # E(y) for y in U, kept: See(j, lambda) = E(lambda e_j) and
  # Mj1(j, lambda) = E(lambda f_j)
  root := {kind, j, lambda} -> RECOG.Form_RootElementCode(RF, kind, j, lambda);
  siegels := rec();
  siegel := function(y)
    local w, key;
    w := [root("See", 2, y[3]), root("Mj1", 2, y[4]),
          root("See", 3, y[5]), root("Mj1", 3, y[6])];
    key := JoinStringsWithSeparator(List(w, c -> String(c[2])), "_");
    if not IsBound(siegels.(key)) then
      siegels.(key) := times(List(w, c -> c[1]));
    fi;
    return siegels.(key);
  end;

  # b_i, an involution, X_i = b_i g^i, X_i^-1 = g^-i b_i, and the links
  # X_i X_j^-1 = b_i g^(i-j) b_j, kept
  bword := function(i)
    if data.maps[i] = fail then
      return id;
    fi;
    return CallFuncList(RECOG.Form_RootElement,
                        Concatenation([RF], data.maps[i]));
  end;
  xs := [];
  X := function(i)
    if not IsBound(xs[i]) then
      xs[i] := [times([bword(i), power(i)])];
      xs[i][2] := times([power(-i), bword(i)]);
    fi;
    return xs[i];
  end;
  links := rec();
  link := function(i, j)
    local key;
    if i = j then
      return id;
    fi;
    key := Concatenation(String(i), "_", String(j));
    if not IsBound(links.(key)) then
      links.(key) := times([bword(i), power(i - j), bword(j)]);
    fi;
    return links.(key);
  end;

  # The element of Q for the record <target> of
  # RECOG.Sp_EvenGoingUpData, whose factors are the words <word>(y):
  # those of the injections, each conjugated by the product k_j ... k_r of
  # the steps after it, k_j = X_(i_j)^-1 word(y_j) X_(i_j); with
  # M_j = word(y_j) X_(i_j) X_(i_(j+1))^-1 M_(j+1) that product is
  # X_(i_j)^-1 M_j
  element := function(target, word)
    local items, res, M, next, n, item;
    items := target.items;
    res := [word(target.rem)];
    M := id;
    next := fail;
    for n in [Length(items), Length(items) - 1 .. 1] do
      item := items[n];
      if item[1] = "step" then
        if next = fail then
          M := times([word(item[3]), X(item[2])[1]]);
        else
          M := times([word(item[3]), link(item[2], next), M]);
        fi;
        next := item[2];
      else
        Add(res, word(item[2])^times([X(next)[2], M]));
      fi;
    od;
    return times(Reversed(res));
  end;

  # T(e, lambda) as a root element "Le": T(e, 1)^(delta^k) = T(e, gamma^(2k))
  T0 := element(data.T, siegel);
  RF.Le := List([0 .. ext - 1], k -> T0^(RF.torus^k));
  RF.bases.Le := Basis(f, List([0 .. ext - 1], k -> gamma^(2 * k)));
  RF.powers.Le := [];
  Le := l -> RECOG.Form_RootElement(RF, "Le", 2, l);

  # R(y, lambda) = E(y) T(e, lambda + theta(y)) for y in U meet e^perp
  radical := y -> times([siegel(y[1]),
                         Le(y[2] + y[1]{[3, 5]} * y[1]{[4, 6]})]);
  z := RF.s * RF.("s'") * element(data.Z, radical);
  c := z * G * z^-1 * element(data.R, radical);

  # T(b_(m+1)/kappa, l), and the map b_1 -> l b_(m+1)/kappa,
  # b_(m+1)/kappa -> b_1/l
  cm := c^m;
  Lf := l -> Le(l / kappa^2)^cm;
  weyl := l -> Lf(l) * Le(l^-1) * Lf(l);
  s := weyl(one);
  t := Lf(one);
  delta := weyl(gamma) * s^-1;
  v := c * weyl(kappa)^-1;

  # x = R(b_2, 0) = E(w0) E(w0)^k T(e, b) for k = T(b_2, 1/b), as
  # E(w0) E(w0)^k = R(b_2, b); if beta(w0, b_2) = 0 for all four w0, then
  # the same for T(b_(m+2)/kappa, 1/a) gives R(b_(m+2)/kappa, 0) = x^(s^v)
  w0 := RECOG.Form_RootElement(RF, data.x.kind, data.x.j, one);
  if IsBound(data.x.b) then
    k := Le(data.x.b^-1)^c;
    x := w0 * w0^k * Le(data.x.b);
  else
    k := Lf(data.x.a^-1)^c;
    x := (w0 * w0^k * Le(data.x.a))^((s^v)^-1);
  fi;
  u := (x^-1)^s * x^(s^v) * (x^-1)^s;

  return [s, t, delta, u, x, v];
end;

# The number of elements g h, h in H, which the GoingUp tries after
# a random g before it draws another one (see
# RECOG.Sp_GoingUpCheapTries)
RECOG.Sp_EvenGoingUpCheapTries := 14;

# The GoingUp for Sp, q even: as RECOG.Sp_GoingUp, with
# Omega^+(6,q) in place of Sp(4,q) and init.n = 6; the first six rows of
# init.bas are a standard basis for the quadratic form of that
# Omega^+(6,q), whose polar form is a multiple of the form of <G>.
RECOG.Sp_EvenGoingUp := function(G, init)
  local f, q, d, bas, basi, N, F, hs, basU, basiU, k, gm, g, word, i, data,
        words;

  f := DefaultFieldOfMatrixGroup(G);
  q := Size(f);
  d := DimensionOfMatrixGroup(G);
  bas := MutableCopyMat(init.bas);
  ConvertToMatrixRep(bas, f);
  basi := bas^-1;

  N := RECOG.Sp_EvenGoingUpPowers(d, q);
  F := GeneratorsWithMemory(ListWithIdenticalEntries(8, ()));
  # h - 1 on U for the standard generators h of H
  hs := List(RECOG.ClassicalStandardGenerators("O+", 6, f).all,
             h -> h - One(h));
  basU := bas{[1 .. 6]};
  basiU := TransposedMat(basi){[1 .. 6]};
  k := RECOG.Sp_EvenGoingUpCheapTries;
  repeat
    if k = RECOG.Sp_EvenGoingUpCheapTries then
      gm := PseudoRandom(G);
      g := StripMemory(gm);
      word := F[8];
      k := 0;
    else
      # g h for the next of these h, in turn, in O(d^2) and one node
      i := k mod Length(hs) + 1;
      k := k + 1;
      g := g + (TransposedMat(List(basiU, c -> g * c)) * hs[i]) * basU;
      ConvertToMatrixRep(g, q);
      word := word * F[i];
    fi;
    data := RECOG.Sp_EvenGoingUpData(f, d, g, bas, basi, N);
    if IsString(data) then
      Info(InfoRecog_ClassicalNatural, 3, "GoingUp: ", data);
    fi;
    # if g preserves a quadratic form which H preserves, <H, g> has no
    # transvection and the span test fails, also for every g h
    if data = "span test failed" then
      k := RECOG.Sp_EvenGoingUpCheapTries;
    fi;
  until IsRecord(data);

  words := RECOG.Sp_EvenGoingUpWords(f, d, data,
               Concatenation(F{[1 .. 7]}, [word]));
  return rec( slp := CompositionOfStraightLinePrograms(SLPOfElms(words),
                         IntegratedStraightLineProgram(
                             [init.slp, SLPOfElms([gm])])),
              bas := data.basis );
end;

#############################################################################
##
##  A transvection of Sp(V), q even, from Siegel transformations of two
##  quadratic forms, for RECOG.FindStdGensSp4Even (see BaseCase.gi). For a
##  quadratic form Q with polar form beta, g in Sp(V) with
##  Q o g^-1 = Q + beta(-, c)^2, v singular with beta(v, c) = 0, and w
##  orthogonal to v,
##     rho^Q(v, w) rho^(Q o g^-1)(v, w) = T(v, beta(w, c)^2),
##  since in characteristic 2 rho^Q(v, w) = 1 + N_A + Q(w) N_T with
##  x N_A = beta(x, w) v + beta(x, v) w and x N_T = beta(x, v) v, whose
##  products vanish; and rho^(Q o g^-1)(v, w) = rho^Q(v g^-1, w g^-1)^g.
##  For v and w in U meet Ug both factors are words in generators of
##  Omega(U, Q) and g.
##
#############################################################################

# The vector c with Q o <g>^-1 = Q + beta(-, c)^2 for the standard
# quadratic form Q of type + on GF(q)^<d>, q = Size(<f>) even, and an
# isometry <g> of its polar form beta: the difference is a sum of squares
# of coordinates, with coefficients Q(b_k g^-1) - Q(b_k) = l_k^2, l = c J
# for the Gram matrix J of beta, and J^-1 = J
RECOG.Sp_EvenFormDifference := function(g, d, f)
  local gi, gA, l;

  gi := g^-1;
  gA := gi * RECOG.ClassicalStandardQuadraticForm("O+", d, f);
  l := List([1 .. d], k -> RECOG.SqrtFFE2(gA[k] * gi[k], Size(f)));
  return l * RECOG.ClassicalStandardForm("O+", d, f);
end;

# Vectors v and w for the transvection T(v, 1) of the head of this file,
# given the matrix <g> of an element of Sp(<d>,q), q = Size(<f>) even,
# relative to a standard basis of the form Q of type +, and the span U of
# its first <n> vectors: v, w in U meet Ug, v singular with beta(v, c) = 0
# and beta(v, w) = 0, and beta(w, c) = 1. Returns a record with components
# `v` and `w`, or fail if there are none, for example if c is orthogonal
# to U meet Ug.
RECOG.Sp_EvenTransvectionVectors := function(g, n, d, f)
  local form, cJ, X, i, w, wJ, K, S, sing;

  form := RECOG.ClassicalForm("O+", d, f);
  cJ := RECOG.Sp_EvenFormDifference(g, d, f) * form.gram;
  if n = d then
    X := IdentityMat(d, f);
  else
    X := SumIntersectionMat(IdentityMat(d, f){[1 .. n]}, g{[1 .. n]})[2];
  fi;
  i := First([1 .. Length(X)], k -> not IsZero(X[k] * cJ));
  if i = fail then
    return fail;
  fi;
  w := X[i] / (X[i] * cJ);
  wJ := w * form.gram;

  # v in the subspace S of X orthogonal to w and c
  K := NullspaceMat(TransposedMat([List(X, x -> x * wJ),
                                   List(X, x -> x * cJ)]));
  if K = [] then
    return fail;
  fi;
  S := K * X;
  sing := RECOG.FormQuadSingularVector(form, S, S * form.gram,
              List(S, x -> RECOG.FormQuadraticValue(form, x)));
  if sing = fail then
    return fail;
  fi;
  return rec( v := sing.e, w := w );
end;
