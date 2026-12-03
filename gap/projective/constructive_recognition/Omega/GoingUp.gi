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
##  The GoingUp for orthogonal groups, from Omega^+(6,q) to
##  Omega^e(d,q) in one step, modelled on that for SU (see
##  ../SU/GoingUp.gi).
##
##  Vectors are rows in the descent basis. Its first six vectors form
##  a standard basis of U = <e_1, f_1, e_2, f_2, e_3, f_3>, and the
##  others span U^perp. The forms beta and Q are normalized by
##  beta(e_1, f_1) = 1. The group H = Omega(U) fixes U^perp pointwise,
##  S = <e_2, f_2, e_3, f_3>, and e = e_1. For singular p and y in p^perp,
##
##      rho(p, y): x -> x + beta(x, y) p - beta(x, p) (y + Q(y) p)
##
##  is the Siegel transformation of GoingUp.gi, with
##  rho(p, y) rho(p, y') = rho(p, y + y'), rho(p, y + a p) = rho(p, y),
##  rho(c p, y) = rho(p, c y), and rho(p, y)^k = rho(pk, yk) for isometries
##  k. So Q = { rho(e, y) } is abelian, the unipotent radical of the
##  stabiliser of <e>, and H contains the rho(e, y) with y in S. For a
##  random g in G = Omega(V):
##
##   1. Elements of Q, as for SU but without central parts: with P_i the
##      projection of e g^-i to U, p_i = e_1 + c f_j or e_1 + c e_j
##      (j = 2, 3) orthogonal to P_i, and L_i the 3-space of the D in
##      U meet <P_i, p_i>^perp with no e_1-coordinate, a step D g^i takes
##      w to w + D g^i when Q(A + D) = Q(A) for the projection A of w g^-i
##      to U, by conjugation with g^-i h g^i, h = rho(p_i, -D / beta(A, p_i)).
##      Chains of steps start from seeds rho(e, s), s in S, and the
##      product of the chains and an element of H meet Q is the element
##      wanted. A step which cannot start a chain is split in two at the
##      same power, or put after a helper step E g^j whose negative is
##      left to another chain.
##   2. A cycle c = g rho_1 rho_2 which is the standard generator v
##      relative to a new standard basis b_1 = e', f_1, ...: e' is an
##      isotropic Krylov vector of g, rho_1 a Siegel transformation which
##      makes g stabilise a maximal totally singular E containing e', and
##      rho_2 in the radical of e' corrects the action on E and on a dual
##      F (see RECOG.Omega_GoingUpCycle). For type +, rho_1 is in
##      general rho(f, mu f g) for a singular f.
##   3. Transporters z_p = s s' rho(e, f_1 - p), which map e to p for
##      singular p with beta(p, e) = 1: rho(p, y) = rho(e, y z_p^-1)^(z_p).
##      They give rho_1 and rho_2 from elements of Q, and for p = e',
##      p = f_1 and p = f cheap Siegel transformations rho(p, w) with w in
##      S z_p.
##   4. For p, p' with transporters and beta(p, p') = 0, the commutator of
##      rho(p, w) and rho(p', y), w in S z_p orthogonal to p', y in
##      S z_p' orthogonal to p, is rho(p, beta(w, y) p'). With p, p' in
##      {b_1, b_2, f_1, f_2}, b_2 = b_1 c and f_2 = f_1 c, these give the
##      standard generators on the first two pairs, and with p = f,
##      p' = f g the element rho_1 of type +; for the types - and o,
##      an element rho(b_1, a) of Q for each basis vector a of the
##      anisotropic part gives the others.
##
##  So four elements of Q are needed for type +: for z_(e'), z_f, rho_2
##  and z_(f_1). For the types o and -, rho_1 = rho(u, z) with z not
##  singular needs z_u and an element of Q for rho_1, and there is one
##  element of Q per anisotropic basis vector: six resp. seven. The Siegel
##  transformations come from elements of Q, not from eliminations in
##  Omega(U).
##
#############################################################################

# The number N of powers g^i which the GoingUp for Omega(<d>,<q>)
# tries: each gives three vectors, which behave like random vectors of
# e^perp, and d - 6 independent ones are needed. A power gives none with
# probability q^-4 (P_i orthogonal to S), so N (1 - q^-4) are expected to
# give some, with a standard deviation below sqrt(N q^-4); the last term
# exceeds three of those
RECOG.Omega_GoingUpPowers := {d, q} -> QuoInt(d * q^4, 3 * (q^4 - 1))
                                             + 6 + 3 * RootInt(QuoInt(d, q^4));

# The cycle of the GoingUp: <g> is an element of Omega(V) of type
# <type> with squarefree characteristic polynomial, relative to a standard
# basis, <form> the form of RECOG.ClassicalForm, <ep> a singular vector
# with beta(ep, ep g^j) = 0 for |j| < k and beta(ep, ep g^k) <> 0, where
# k = m - 1 for type + and k = m otherwise, m the number of hyperbolic
# pairs. This follows the draft of [EHNPR] ('Constructing the enlarged
# group', two Siegel transformations). Let V = H + W_0 with W_0
# anisotropic of dimension r (0, 2, 1 for the types +, -, o) and H
# hyperbolic with m pairs, and eps = (-1)^(m-1):
#  - for r = 0, E_0 = <ep, ..., ep g^(m-2)> is totally singular;
#    E = E_0 + <w> for a singular w in E_0^perp, and D = E meet E g =
#    <ep g, ..., ep g^(m-2)>; with the basis ep, w of E/D and the dual
#    basis f_1, f_2 of E g/D, rho(u, z), u = w - f_1, z = ep + f_2, maps
#    f_1 to w and f_2 to -ep and fixes D, so k = g rho(u, z) stabilises
#    E, with ep cyclic on E. Replacing w by c w multiplies the determinant
#    of k on E by c^2, and it is a square, as k is in Omega, so one c
#    makes it 1. Before this, rho_1 = rho(f, mu f g) is tried;
#  - for r > 0, E = <ep, ..., ep g^(m-1)> is maximal totally singular.
#    With y = ep g^m, c0 = beta(ep, y), D = <ep g, ..., ep g^(m-1)> and
#    A_1 a complement of D in <D, ep, y>^perp, anisotropic of dimension r:
#    for t in A_1 with Q(t) = -eps c0, u = ep + eps y + t is singular,
#    z = (y - eps ep) / c0 is orthogonal to it, and rho(u, z) fixes D and
#    maps y to eps ep. So k = g rho(u, z) is the signed cycle on the
#    ep g^i, with determinant 1 on E, and acts on E^perp / E = A_1 as g
#    followed by the reflection in t. That is in Omega(A_1), so g acts on
#    A_1 as a reflection in some t_0, and t = t_0 up to a scalar makes k
#    trivial on E^perp / E;
#  - with the companion basis b_i of E for k and a totally singular dual
#    F, rho(ep, w') for w' in F corrects k on E to the signed cycle c of
#    the pair cycle. For r > 0, a in A = (E + F)^perp has a c = a +
#    theta(a) with theta(a) in E; as E = E (c - 1) + <b_1>, some
#    A_2 = {a + psi(a)}, psi(a) in E, has a c = a + tau(a) b_1, and
#    rho(ep, -a_0) with beta(a, a_0) = tau(a) makes c fix A_2 pointwise.
#    Then a shear of the dual basis in A_2^perp leaves the remainder
#    rho(ep, y'), y' in E, so c = k rho(ep, w' - a_0 - y').
# In characteristic 2, eps = 1, and the dual basis takes Q into account.
# Returns a string saying why g is of no use, or a record with the
# following components:
#  - `u`, `z`: the Siegel transformation rho_1 = rho(u, z), u singular
#  - `mu` (if z = mu u g): mu
#  - `s`: the vector of rho_2 = rho(ep, s)
#  - `basis`: a standard basis, as a matrix, whose first vector is ep and
#    relative to which c = g rho_1 rho_2 is the standard generator v
RECOG.Omega_GoingUpCycle := function(f, type, g, form, ep)
  local q, p, d, r, m, J, Q, beta, X, siegel, rhoApply, rhoApplyMat, eps, x,
        i, E0, K, T, w, res, first, lam, u, z, y, c0, D, A1, basis1, phi, t,
        mu, rho1, rho2, s, addSiegel, c1, c1Mat, orb, a, B, BJ, heads, cols,
        Fc, f0, f0J, f0Q, dual, fv, A, CM, M1, taus, th, sol, A2, GA, a0, P,
        next, sg, XX, AA, S, delta, half, sv, tau, basis, aniso, fvc, ws, Yv,
        C, Psi, ell, fp, c, fg, eqs, cheap, standard, perp;

  q := Size(f);
  p := Characteristic(f);
  d := NrRows(g);
  r := 0;
  if type = "O-" then
    r := 2;
  elif type = "O" then
    r := 1;
  fi;
  m := (d - r) / 2;
  J := form.gram;
  Q := v -> RECOG.FormQuadraticValue(form, v);
  beta := {v, w} -> v * J * w;
  X := Indeterminate(f);
  # x rho(u, z) = x + beta(x, z) u - beta(x, u) (z + Q(z) u), with J u^T,
  # J z^T and z + Q(z) u computed once per Siegel transformation, so that
  # applying it costs two dot products
  siegel := {u, z} -> rec( u := u, Ju := J * u, Jz := J * z,
                           zz := z + Q(z) * u );
  rhoApply := {R, v} -> v + (v * R.Jz) * R.u - (v * R.Ju) * R.zz;
  # the same for the rows of a matrix
  rhoApplyMat := {R, V} -> V + TransposedMat([V * R.Jz, -(V * R.Ju)])
                                * [R.u, R.zz];
  eps := (-One(f))^(m - 1);
  cheap := fail;
  # the vectors orthogonal to those in the list L; TransposedMat of a list
  # of compressed vectors is uncompressed, and NullspaceMat is slow on it
  perp := function(L)
    L := ShallowCopy(L);
    ConvertToMatrixRep(L, q);
    return NullspaceMat(J * TransposedMat(L));
  end;

  # x[i + 1] = ep g^i
  x := [ep];
  for i in [1 .. m] do
    x[i + 1] := x[i] * g;
  od;

  if r = 0 then
    # E = E_0 + <w>, E_0 = <ep, ..., ep g^(m-2)>, w singular in E_0^perp;
    # u, z with rho(u, z) fixing D = <ep g, ..., ep g^(m-2)> and mapping
    # the dual basis of E g / D to w and -ep
    E0 := x{[1 .. m - 1]};
    K := perp(E0);
    T := BaseSteinitzVectors(K, E0).factorspace;
    # the two singular lines <w>, <w'> of E_0^perp / E_0
    if IsZero(Q(T[2])) then
      ws := [T[2], T[1] - Q(T[1]) / beta(T[1], T[2]) * T[2]];
    else
      ws := List(RootsOfUPol(f, Q(T[2]) * X^2 + beta(T[1], T[2]) * X
                                + Q(T[1])),
                 l -> T[1] + l * T[2]);
    fi;
    if Length(ws) < 2 then
      return "E_0^perp / E_0 is not a hyperbolic plane";
    fi;
    w := ws[1];

    # The long root element rho(f, mu f g) for f in E' = E_0 + <w'>: in
    # W = D^perp / D, E and E g are complementary planes of one family,
    # and the planes L of that family complementary to E g are the graphs
    # { y + psi(y) } of the psi: E g -> E with beta(y, psi(y')) alternating.
    # The element of the root group of L which maps E g to E acts there
    # as -psi, of determinant t^2 / det C for the pairing C of (ep, w)
    # with (ep g^(m-1), w g) and the entry t of that alternating matrix;
    # so det(k on E) = (-1)^m t^2 / det C, and t^2 = (-1)^m det C makes it
    # 1. L meets E' in a point f, with f orthogonal to E_0, and with the
    # lift f + delta ep g^(m-2) for which beta(f, f g) = 0, f g lies in L
    # as well: it is orthogonal to f, and it lies in E' g, which meets E'
    # in D only.
    Yv := [x[m], w * g];
    C := [ep, w] * J * TransposedMat(Yv);
    if RankMat(C) < 2 then
      return "E meets E g in more than D";
    fi;
    for t in RootsOfUPol(f, X^2 - (-1)^m * DeterminantMat(C)) do
      Psi := TransposedMat(TransposedMat(C)^-1
                           * [[Zero(f), t], [-t, Zero(f)]]);
      ell := List([1, 2], j -> Yv[j] + Psi[j] * [ep, w]);
      res := NullspaceMat(List(ell, l -> [beta(l, ep), beta(l, ws[2])]));
      if Length(res) <> 1 then
        continue;
      fi;
      fp := res[1] * ell;
      c := beta(fp, x[m]);
      if IsZero(c) then
        continue;
      fi;
      fp := fp - beta(fp, fp * g) / c * x[m - 1];
      fg := fp * g;
      # mu with x rho(fp, mu fg) in E = (ep, w)^perp meet D^perp for x in
      # E g: beta(x, y) + mu (beta(x, fg) beta(fp, y) - beta(x, fp)
      # beta(fg, y)) = 0
      eqs := List(Cartesian(Yv, [ep, w]),
                  xy -> [beta(xy[1], xy[2]),
                         beta(xy[1], fg) * beta(fp, xy[2])
                         - beta(xy[1], fp) * beta(fg, xy[2])]);
      c := First(eqs, e -> not IsZero(e[2]));
      if c = fail then
        continue;
      fi;
      mu := -c[1] / c[2];
      if ForAll(eqs, e -> IsZero(e[1] + mu * e[2])) then
        cheap := rec( u := fp, z := mu * fg, mu := mu );
        break;
      fi;
    od;

    # otherwise u, z and k = g rho(u, z) of the construction above for w,
    # and the coefficient of ep in ep k^m relative to the ep k^i
    first := function(w)
      local Yv, C, u, z, R, orb, i;
      Yv := [x[m], w * g];
      C := [ep, w] * J * TransposedMat(Yv);
      if RankMat(C) < 2 then
        return fail;
      fi;
      Yv := TransposedMat(C^-1) * Yv;
      u := w - Yv[1];
      z := ep + Yv[2];
      R := siegel(u, z);
      orb := [ep];
      for i in [2 .. m + 1] do
        orb[i] := rhoApply(R, orb[i - 1] * g);
      od;
      if RankMat(orb{[1 .. m]}) < m then
        return fail;
      fi;
      return rec( u := u, z := z,
                  a0 := SolutionMat(orb{[1 .. m]}, orb[m + 1])[1] );
    end;
    if cheap <> fail then
      res := cheap;
    else
      res := first(w);
      if res = fail then
        return "E meets E g in more than D";
      elif res.a0 <> eps then
        lam := RootsOfUPol(f, X^2 - eps / res.a0);
        if lam = [] then
          return "determinant on E not a square";
        fi;
        res := first(lam[1] * w);
        if res = fail or res.a0 <> eps then
          return "determinant on E";
        fi;
      fi;
    fi;
    u := res.u;
    z := res.z;
  else
    # E = <ep, ..., ep g^(m-1)>, y = ep g^m, A_1 a complement of D in
    # <D, ep, y>^perp, and rho(u, z) with u = ep + eps y + t, t in A_1,
    # z = (y - eps ep) / c_0, which fixes D and maps y to eps ep
    y := x[m + 1];
    c0 := beta(ep, y);
    D := x{[2 .. m]};
    K := perp(Concatenation(D, [ep, y]));
    A1 := BaseSteinitzVectors(K, D).factorspace;
    if Length(A1) <> r or IsZero(c0) then
      return "no anisotropic complement";
    fi;
    basis1 := Concatenation(D, [y], A1);
    phi := a -> SolutionMat(basis1, a * g){[m + 1 .. m + r]} * A1;
    if r = 2 then
      t := First(List(A1, a -> phi(a) - a), v -> not IsZero(v));
    else
      t := A1[1];
    fi;
    if t = fail then
      return "g is trivial on A_1";
    fi;
    mu := RootsOfUPol(f, X^2 + eps * c0 / Q(t));
    if mu = [] then
      return "no anisotropic vector of the right norm";
    fi;
    t := mu[1] * t;
    u := ep + eps * y + t;
    z := (y - eps * ep) / c0;
  fi;

  # c1 = g rho(u, z) rho(ep, s_1) ... rho(ep, s_k) = g rho(u, z) rho(ep, s),
  # s = s_1 + ... + s_k, as the s_i are orthogonal to ep
  rho1 := siegel(u, z);
  s := Zero(ep);
  rho2 := siegel(ep, s);
  addSiegel := function(si)
    s := s + si;
    rho2 := siegel(ep, s);
  end;
  c1 := v -> rhoApply(rho2, rhoApply(rho1, v * g));
  c1Mat := V -> rhoApplyMat(rho2, rhoApplyMat(rho1, V * g));

  # the companion basis b_i of E for k = g rho(u, z), a totally singular
  # dual F, and rho(ep, s), which corrects k on E to the signed cycle
  orb := [ep];
  for i in [2 .. m + 1] do
    orb[i] := c1(orb[i - 1]);
  od;
  if RankMat(orb{[1 .. m]}) < m then
    return "ep not cyclic on E";
  fi;
  a := SolutionMat(orb{[1 .. m]}, orb[m + 1]);
  if a = fail or a[1] <> eps then
    return "k on E";
  fi;
  B := [ep];
  for i in [1 .. m - 1] do
    Add(B, c1(B[i]) - a[m - i + 1] * ep);
  od;
  lam := Concatenation([Zero(f)], List([1 .. m - 1], i -> -a[m - i + 1]));
  ConvertToMatrixRep(B, q);

  # vectors f0 with beta(B_i, f0_j) = delta_ij, supported on m columns of
  # B J at which it is invertible, with f0 J and, for q even, f0 R, R the
  # matrix of Q
  BJ := B * J;
  heads := SemiEchelonMat(BJ).heads;
  cols := Filtered([1 .. d], k -> heads[k] > 0);
  Fc := TransposedMat(BJ{[1 .. m]}{cols})^-1;
  f0 := NullMat(d, m, f);
  f0{cols} := TransposedMat(Fc);
  f0 := TransposedMat(f0);
  ConvertToMatrixRep(f0, q);
  f0J := Fc * J{cols};
  f0Q := fail;
  if p = 2 then
    f0Q := Fc * form.quad{cols};
  fi;
  # a totally singular dual of E = <B> from these
  dual := function(f0, f0J, f0Q)
    local Gr, L, i, j;
    if p > 2 then
      return f0 - (f0J * TransposedMat(f0)) * B * Inverse(2 * One(f));
    fi;
    # f0_j + Q(f0_j) B_j + sum_(i < j) beta(f0_j, f0_i) B_i
    Gr := f0Q * TransposedMat(f0);
    L := NullMat(m, m, f);
    for j in [1 .. m] do
      L[j][j] := Gr[j][j];
      for i in [1 .. j - 1] do
        L[j][i] := Gr[j][i] + Gr[i][j];
      od;
    od;
    return f0 + L * B;
  end;
  fv := dual(f0, f0J, f0Q);
  addSiegel(lam * fv);
  Assert(1, ForAll([1 .. m - 1], i -> c1(B[i]) = B[i + 1])
            and c1(B[m]) = eps * B[1]);

  A2 := [];
  if r > 0 then
    # A_2, with a c = a + tau(a) b_1, from theta(a) = psi(a) (c - 1) +
    # tau(a) b_1, and a_0 with beta(a, a_0) = tau(a); A = <B, fv>^perp is
    # the projection of A_1 unless A_1 meets <B, fv>
    A := A1 - (A1 * J * TransposedMat(fv)) * B
         - (A1 * J * TransposedMat(B)) * fv;
    if RankMat(A) < r then
      A := perp(Concatenation(B, fv));
    fi;
    CM := NullMat(m, m, f);
    for i in [1 .. m - 1] do
      CM[i][i + 1] := One(f);
    od;
    CM[m][1] := eps;
    M1 := Concatenation(CM - IdentityMat(m, f), [IdentityMat(m, f)[1]]);
    taus := [];
    for i in [1 .. r] do
      th := SolutionMat(B, c1(A[i]) - A[i]);
      if th = fail then
        return "A not mapped into A + E";
      fi;
      sol := SolutionMat(M1, -th);
      Add(A2, A[i] + sol{[1 .. m]} * B);
      Add(taus, -sol[m + 1]);
    od;
    GA := (A2 * J * TransposedMat(A2))^-1;
    a0 := (taus * GA) * A2;
    addSiegel(-a0);
    Assert(1, ForAll(A2, v -> c1(v) = v));
    # a totally singular dual of E in A_2^perp
    P := (f0J * TransposedMat(A2)) * GA;
    f0 := f0 - P * A2;
    f0J := f0J - P * (A2 * J);
    if p = 2 then
      f0Q := f0Q - P * (A2 * form.quad);
    fi;
    fv := dual(f0, f0J, f0Q);
  fi;

  # the shear of the dual basis: f_i c = s_i f_(i+1) +
  # sum_k X_ik b_k, s_m = eps, and a shear f_i -> f_i + sum_k S_ik b_k, S
  # alternating, moves the remainder to row and column m, where
  # c = v rho(ep, y) with y in E
  next := i -> i mod m + 1;
  sg := ListWithIdenticalEntries(m, One(f));
  sg[m] := eps;
  fvc := c1Mat(fv);
  XX := (fvc - List([1 .. m], i -> sg[i] * fv[next(i)])) * J
        * TransposedMat(fv);
  AA := List([1 .. m], i -> List([1 .. m], j -> sg[j] * XX[i][next(j)]));
  S := NullMat(m, m, f);
  for delta in [1 .. QuoInt(m, 2)] do
    half := 2 * delta = m;
    sv := [];
    sv[1] := Zero(f);
    for i in [1 .. m - 1] do
      if half and i = delta then
        break;
      fi;
      tau := sg[i] * sg[(i + delta - 1) mod m + 1];
      sv[i + 1] := (AA[i][(i + delta - 1) mod m + 1] + sv[i]) / tau;
    od;
    if half then
      for i in [1 .. delta] do
        sv[i + delta] := -sv[i];
      od;
    fi;
    for i in [1 .. m] do
      S[i][(i + delta - 1) mod m + 1] := sv[i];
      if not half then
        S[(i + delta - 1) mod m + 1][i] := -sv[i];
      fi;
    od;
  od;
  fv := fv + S * B;
  y := fv[1] - eps * c1(fv[m]);
  addSiegel(-y);

  basis := [];
  for i in [1 .. m] do
    basis[2 * i - 1] := B[i];
    basis[2 * i] := fv[i];
  od;
  if r > 0 and p = 2 then
    aniso := RECOG.FormQuadAnisotropicBasis(form, A2, A2 * J, List(A2, Q));
  elif r > 0 then
    aniso := RECOG.FormAnisotropicBasis(form, A2, A2 * J);
  fi;
  if r > 0 then
    if aniso = fail then
      return "no standard basis of A_2";
    fi;
    Append(basis, aniso);
  fi;
  ConvertToMatrixRep(basis, q);
  standard := RECOG.ClassicalForm(type, d, f);
  if basis * J * TransposedMat(basis) <> standard.gram
     or (p = 2 and List(basis, Q) <> DiagonalOfMat(standard.quad))
     or c1Mat(basis)
        <> RECOG.ClassicalStandardGenerators(type, d, f).v * basis then
    return "cycle basis check failed";
  fi;
  res := rec( u := u, z := z, s := s, basis := basis );
  if cheap <> fail then
    res.mu := cheap.mu;
  fi;
  return res;
end;

# The linear algebra of the GoingUp for the element <g> of
# Omega(<d>,q) of type <type>, q = Size(<f>): <Bi> is the inverse of <B>
# and the i <= <N> are tried. If init.form is given, it is the normalized
# form in the descent basis <B>. Otherwise <B> is standard. Returns
# a string saying why g is of no use, or a record with the following
# components:
#  - `basis`: the new standard basis, as a matrix
#  - `roots`: roots[i] is a record with `kind`, "Sff" or "M1j", `j`, 2 or
#    3, and `c`, for the root element b_i^-1 = kind(j, c) of H
#  - `plans`: a record of the elements rho(e, w) of Q, each a record with
#    the list `chains` of records with the seed rho(e, s), s in S given by
#    its coordinates `seed`, and the list `steps` of records with `i` and
#    `y`, where h = b_i rho(e, y) b_i^-1; and with `rem`, the last factor
#    rho(e, rem), rem in U. The plans `Z`, `T1` and `F` belong to
#    transporters z_p = s s' rho(e, f_1 - p), `rho1` (unless rho_1 is a
#    commutator) and `rho2` to rho_1 and rho_2 conjugated to e, and `A1`,
#    `A2` to the rho(b_1, a) for the basis vectors a of the anisotropic
#    part
#  - `fixPow`: the power k of g with rho_1 = rho(u', z')^(g^k) for the
#    centre u' of the transporter `T1`
#  - `fixScale` (only if there is no plan `rho1`): the l with
#    rho(u', z') = rho(P, l P g) for the centre P of `T1`, the commutator
#    `fix` of `rhos`
#  - `fpow`: the power of c which maps the centre of the transporter `F`
#    to a multiple of f_1
#  - `beta0`: beta(f_j, e) for that centre f_j / beta0
#  - `rhos`: a record of the Siegel transformations of Step 4, each a
#    record with the indices `c1`, `c2` of the centres in b_1, b_2, f_1,
#    f_2, P, P g, and the coordinates `a`, `b` in S of the commutator
#    factors
#  - `aniso`: the parameters of the anisotropic part (types - and o)
RECOG.Omega_GoingUpData := function(f, d, type, g, B, Bi, N, init...)
  local q, p, one, zero, r, m, form, J, Q, beta, form6, J6, Q6, beta6, id,
        id6, gB, K, i, top, Kinv, a, a0, co, chi, x, o, extend, S, phi,
        args, pc, k, val, vec, ppol, ep, cyc, std6, s1, s1i, rhoApply, toU,
        trans, transInv, P, c, pw, toE, rowOf, phiK, proj, rows, where, D, T,
        solve, orbitCoords, stepFor, seedAcc, newChain, plan, targets,
        Pfix, yfix, j, beta0, PF, res, name, Bn, Bni, vstd, cApply, centres,
        frame, findX, rhos, need, L, pr, xinv, back, pairs, fixPow, fixVal;

  q := Size(f);
  p := Characteristic(f);
  one := One(f);
  zero := Zero(f);
  r := 0;
  if type = "O-" then
    r := 2;
  elif type = "O" then
    r := 1;
  fi;
  m := (d - r) / 2;
  if not IsEmpty(init) and IsBound(init[1].form) then
    form := init[1].form;
  else
    form := RECOG.ClassicalForm(type, d, f);
  fi;
  J := form.gram;
  Q := v -> RECOG.FormQuadraticValue(form, v);
  beta := {v, w} -> v * J * w;
  form6 := RECOG.ClassicalForm("O+", 6, f);
  J6 := form6.gram;
  Q6 := v -> RECOG.FormQuadraticValue(form6, v);
  beta6 := {v, w} -> v * J6 * w;
  id := IdentityMat(d, f);
  id6 := IdentityMat(6, f);
  gB := B * g * Bi;
  ConvertToMatrixRep(gB, q);

  # K[k+1] = e g^k, and chi = x^d - sum_j a_j x^j
  K := [id[1]];
  for i in [1 .. d] do
    K[i + 1] := K[i] * gB;
  od;
  top := Remove(K);
  ConvertToMatrixRep(K, q);
  Kinv := Inverse(K);
  if Kinv = fail then
    return "e is not cyclic";
  fi;
  a := top * Kinv;
  a0 := a[1];
  co := Concatenation(-PlainListCopy(a), [one]);
  chi := UnivariatePolynomial(f, co);
  if DegreeOfLaurentPolynomial(Gcd(chi, Derivative(chi))) > 0 then
    return "the characteristic polynomial has a repeated factor";
  elif p = 2 and IsZero(Value(chi, one)) then
    return "the characteristic polynomial has the root 1";
  fi;
  x := IndeterminateOfUnivariateRationalFunction(chi);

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
  S := List([1 .. 6], l -> extend(List(K, v -> v[l])));

  # ep = e p(g) g^k / val, for the least k with val = beta(e p(g) g^k, e)
  # <> 0; beta(v, e) is the f_1-coordinate of v
  phi := List([0 .. d], i -> S[2][o + i]);
  if r = 1 then
    args := [phi, f, chi, "O"];
  else
    args := [phi, f, chi, "O+"];
  fi;
  if p = 2 then
    Add(args, zero);
  fi;
  pc := CallFuncList(RECOG.Form_IsotropicKrylovPolynomial, args);
  if pc = fail then
    return "no isotropic orbit";
  fi;
  pc := Concatenation(pc, ListWithIdenticalEntries(d - Length(pc), zero));
  k := -1;
  repeat
    k := k + 1;
    val := pc * S[2]{[o + k .. o + k + d - 1]};
  until not IsZero(val) or k = N;
  if IsZero(val) then
    return "no isotropic orbit";
  fi;
  vec := function(r)
    local c;
    c := ShallowCopy(CoefficientsOfUnivariatePolynomial(r));
    Append(c, ListWithIdenticalEntries(d - Length(c), zero));
    ConvertToVectorRep(c, q);
    return c * K;
  end;
  ppol := (UnivariatePolynomial(f, pc) * x^k) mod chi / val;
  ep := vec(ppol);

  cyc := RECOG.Omega_GoingUpCycle(f, type, gB, form, ep);
  if IsString(cyc) then
    return cyc;
  fi;

  # the transporter z_P = s s' rho(e, f_1 - P) for P with beta(P, e) = 1,
  # and its inverse, on vectors; s s' maps e_1 to f_1
  std6 := RECOG.ClassicalStandardGenerators("O+", 6, f);
  s1 := std6.s * std6.("s'");
  s1i := s1^-1;
  rhoApply := {u, z, v} -> v + beta(v, z) * u - beta(v, u) * (z + Q(z) * u);
  toU := function(v, M)
    v := ShallowCopy(v);
    v{[1 .. 6]} := v{[1 .. 6]} * M;
    return v;
  end;
  trans := {P, v} -> rhoApply(id[1], id[2] - P, toU(v, s1));
  transInv := {P, v} -> toU(rhoApply(id[1], P - id[2], v), s1i);
  Assert(1, trans(ep, id[1]) = ep and transInv(ep, ep) = id[1]);

  # the targets w of the plans for rho(e, w)
  targets := rec( Z := id[2] - ep, rho2 := transInv(ep, cyc.s) );
  # rho_1 = rho(u, z) = rho(u', z')^(g^k) for u' = u g^-k, z' = z g^-k,
  # and rho(u', z') = rho(u' / c, c z') with c = beta(u', e), or with u
  # and z exchanged and z negated, if z is singular; the least k with
  # c <> 0. If z = mu u g (the component `mu` of cyc), rho_1 is
  # rho(P, c^2 mu P g)^(g^k) for P = u' / c: a commutator of cheap Siegel
  # transformations with centres P and P g, by Lemma 4 of the note
  xinv := (x^(d - 1) - UnivariatePolynomial(f, a{[2 .. d]})) / a0;
  back := {v, k} -> vec(UnivariatePolynomial(f, v * Kinv)
                        * PowerMod(xinv, k, chi) mod chi);
  pairs := [[cyc.u, cyc.z]];
  if IsZero(Q(cyc.z)) and not IsBound(cyc.mu) then
    Add(pairs, [cyc.z, -cyc.u]);
  fi;
  fixPow := First([0 .. Minimum(N, d - 1)],
                  k -> ForAny(pairs, pr -> not IsZero(beta(pr[1], K[k + 1]))));
  if fixPow = fail then
    return "the centre of rho_1 is orthogonal to e";
  fi;
  pr := First(pairs, pr -> not IsZero(beta(pr[1], K[fixPow + 1])));
  fixVal := beta(pr[1], K[fixPow + 1]);
  Pfix := back(pr[1], fixPow) / fixVal;
  yfix := fixVal * back(pr[2], fixPow);
  Assert(1, Pfix[2] = one);
  targets.T1 := id[2] - Pfix;
  if not IsBound(cyc.mu) then
    targets.rho1 := transInv(Pfix, yfix);
  fi;

  # c and its inverse on vectors, from the new basis
  Bn := cyc.basis;
  Bni := Bn^-1;
  vstd := RECOG.ClassicalStandardGenerators(type, d, f).v;
  cApply := function(v, k)
    local i;
    v := v * Bni;
    for i in [1 .. AbsInt(k)] do
      if k > 0 then
        v := v * vstd;
      else
        v := v * TransposedMat(vstd);
      fi;
    od;
    return v * Bn;
  end;

  # the transporter F for f_j / beta(f_j, e), f_1 = f_j c^(1-j)
  j := First([1 .. m], j -> not IsZero(Bn[2 * j][2]));
  if j = fail then
    return "F is orthogonal to e";
  fi;
  beta0 := Bn[2 * j][2];
  PF := Bn[2 * j] / beta0;
  targets.F := id[2] - PF;
  for i in [1 .. r] do
    targets.(Concatenation("A", String(i))) :=
        transInv(ep, Bn[2 * m + i]);
  od;

  # the centres b_1, b_2, f_1 / beta0, f_2 / beta0, with the transporter,
  # the power of c, the vector and the frame S z_P c^k
  frame := function(P, k)
    return List([3 .. 6], l -> cApply(trans(P, id[l]), k));
  end;
  centres := [rec( t := "Z", k := 0, P := ep, frame := frame(ep, 0) ),
              rec( t := "Z", k := 1, P := Bn[3], frame := frame(ep, 1) ),
              rec( t := "F", k := 1 - j, P := Bn[2] / beta0,
                   frame := frame(PF, 1 - j) ),
              rec( t := "F", k := 2 - j, P := Bn[4] / beta0,
                   frame := frame(PF, 2 - j) )];
  Assert(1, ForAll(centres, C -> cApply(trans(PF, id[1]), C.k) = C.P
                                 or C.t = "Z"));

  # the coordinates a, b in S of w = a frame_1 and y = b frame_2 with w
  # orthogonal to P_2, y orthogonal to P_1 and beta(w, y) = 1, for the
  # commutator rho(P_1, beta(w, y) P_2) of rho(P_1, w) and rho(P_2, y);
  # vectors with few nonzero coordinates first
  findX := function(c1, c2)
    local C1, C2, cands, A, Bv, G, val;
    C1 := centres[c1];
    C2 := centres[c2];
    cands := function(vals)
      local res, k, l;
      res := [];
      for k in [1 .. 4] do
        if IsZero(vals[k]) then
          Add(res, id6[k + 2]{[3 .. 6]});
        fi;
      od;
      for k in [1 .. 4] do
        for l in [k + 1 .. 4] do
          if not IsZero(vals[k]) or not IsZero(vals[l]) then
            Add(res, vals[l] * id6[k + 2]{[3 .. 6]}
                     - vals[k] * id6[l + 2]{[3 .. 6]});
          fi;
        od;
      od;
      return res;
    end;
    G := C1.frame * J * TransposedMat(C2.frame);
    for A in cands(List(C1.frame, w -> beta(w, C2.P))) do
      for Bv in cands(List(C2.frame, w -> beta(w, C1.P))) do
        val := A * G * Bv;
        if not IsZero(val) then
          return rec( c1 := c1, c2 := c2, a := A / val, b := Bv );
        fi;
      od;
    od;
    return fail;
  end;
  rhos := rec();
  for need in [["bb", 1, 2], ["bf", 1, 4], ["fb", 3, 2], ["ff", 3, 4]] do
    rhos.(need[1]) := findX(need[2], need[3]);
    if rhos.(need[1]) = fail then
      return "no commutator for the Siegel transformations of Step 4";
    fi;
  od;
  if IsBound(cyc.mu) then
    centres[5] := rec( t := "T1", k := 0, P := Pfix,
                       frame := frame(Pfix, 0) );
    centres[6] := rec( t := "T1", P := Pfix * gB,
                       frame := List(centres[5].frame, v -> v * gB) );
    rhos.fix := findX(5, 6);
    if rhos.fix = fail then
      return "no commutator for rho_1";
    fi;
  fi;

  # p_i = kind(j, c) applied to e, orthogonal to P_i, and a basis L of
  # the D in U meet <P_i, p_i>^perp with D_1 = 0; toE(i, y) = y b_i
  pw := [];
  for i in [1 .. N] do
    P := List(S, s -> s[o - i]);
    pr := First([[3, "Sff", 2], [4, "M1j", 2], [5, "Sff", 3],
                 [6, "M1j", 3]], t -> not IsZero(P[t[1]]));
    if pr = fail then
      continue;
    fi;
    c := -P[2] / P[pr[1]];
    # beta(f_j, P) and beta(e_j, P) are the e_j- and f_j-coordinates of P
    if IsOddInt(pr[1]) then
      pw[i] := rec( p := id6[1] + c * id6[pr[1] + 1] );
    else
      pw[i] := rec( p := id6[1] + c * id6[pr[1] - 1] );
    fi;
    pw[i].kind := pr[2];
    pw[i].j := pr[3];
    pw[i].c := c;
    L := NullspaceMat(TransposedMat([J6 * P, J6 * pw[i].p]));
    L := BaseMat(List(L, v -> v - v[1] * pw[i].p));
    pw[i].L := List(L, PlainListCopy);
  od;
  toE := function(i, y)
    local c, jj;
    c := pw[i].c;
    jj := pw[i].j;
    y := ShallowCopy(y);
    if pw[i].kind = "Sff" then
      y[2] := y[2] + c * y[2 * jj - 1];
      y[2 * jj] := y[2 * jj] - c * y[1];
    else
      y[2] := y[2] + c * y[2 * jj];
      y[2 * jj - 1] := y[2 * jj - 1] - c * y[1];
    fi;
    return y;
  end;

  # the values beta(D g^i, e g^j), 0 <= j < len, for D <> 0 in U
  rowOf := function(i, D, len)
    local DJ, res, l;
    DJ := D * J6;
    res := fail;
    for l in [1 .. 6] do
      if IsZero(DJ[l]) then
        continue;
      elif res = fail then
        res := DJ[l] * S[l]{[o - i .. o - i + len - 1]};
      else
        AddRowVector(res, S[l]{[o - i .. o - i + len - 1]}, DJ[l]);
      fi;
    od;
    return res;
  end;
  # the projection of w g^-i to U, for the list acc of the beta(w, e g^j),
  # 0 <= j < d + N: its values at the basis vectors u of U are the
  # beta(w, u g^i)
  phiK := Kinv{[1 .. 6]};
  proj := function(acc, i)
    local seg;
    seg := acc{[i + 1 .. i + d]};
    return List(phiK, v -> v * seg) * J6;
  end;

  # w = sum_k c_k rows[k], as values at the e g^j
  rows := List([1, 3, 4, 5, 6], l -> rowOf(0, id6[l], d));
  where := [];
  for i in [1 .. N] do
    if IsBound(pw[i]) then
      for D in pw[i].L do
        Add(rows, rowOf(i, D, d));
        Add(where, [i, D]);
      od;
    fi;
  od;
  ConvertToMatrixRep(rows, q);
  T := SemiEchelonMatTransformation(rows);
  solve := function(w)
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
  # the values beta(w, e g^j), 0 <= j < d
  orbitCoords := w -> K * (J * w);

  # the record of the step D g^i from w, where A is the projection of
  # w g^-i to U, or fail
  stepFor := function(i, D, A)
    local a;
    a := beta6(A, pw[i].p);
    if IsZero(a) or not IsZero(beta6(A, D) + Q6(D)) then
      return fail;
    fi;
    return rec( i := i, D := D, y := toE(i, -a^-1 * D) );
  end;
  # a chain with a seed s in S and the step D g^i, or fail: the seed is
  # zeta s_0 for a basis vector s_0 of S, or a combination of two
  seedAcc := List([3 .. 6], l -> rowOf(0, id6[l], d + N));
  newChain := function(i, D)
    local A0, bs, as, QD, cand, k, l, M, sig, st, acc, A;
    A0 := List(seedAcc, s -> proj(s, i));
    bs := List(A0, A -> beta6(A, D));
    as := List(A0, A -> beta6(A, pw[i].p));
    QD := Q6(D);
    cand := [];
    for k in [1 .. 4] do
      if IsZero(as[k]) then
        continue;
      elif IsZero(QD) and IsZero(bs[k]) then
        Add(cand, id6[k + 2]{[3 .. 6]});
      elif not IsZero(QD) and not IsZero(bs[k]) then
        Add(cand, -QD / bs[k] * id6[k + 2]{[3 .. 6]});
      fi;
    od;
    for k in [1 .. 4] do
      for l in [k + 1 .. 4] do
        M := [[bs[k], as[k]], [bs[l], as[l]]];
        if IsZero(QD) then
          Add(cand, bs[l] * id6[k + 2]{[3 .. 6]}
                    - bs[k] * id6[l + 2]{[3 .. 6]});
        elif not IsZero(DeterminantMat(M)) then
          sig := [-QD, one] * M^-1;
          Add(cand, sig[1] * id6[k + 2]{[3 .. 6]}
                    + sig[2] * id6[l + 2]{[3 .. 6]});
        fi;
      od;
    od;
    for sig in cand do
      if IsZero(sig) then
        continue;
      fi;
      A := sig * A0;
      st := stepFor(i, D, A);
      if st <> fail then
        acc := sig * seedAcc;
        AddRowVector(acc, rowOf(i, D, d + N));
        return rec( seed := sig, acc := acc, steps := [st] );
      fi;
    od;
    return fail;
  end;

  # the record for rho(e, w), or a string
  plan := function(w)
    local sol, pending, k, last, chains, ch, pair, st, progress, rest,
          seeds, D1, j, E;

    sol := solve(orbitCoords(w));
    if sol = fail then
      return "span test failed";
    fi;
    pending := [];
    for k in [1 .. Length(where)] do
      if IsZero(sol[k + 5]) then
        continue;
      fi;
      last := Length(pending);
      if last > 0 and pending[last][1] = where[k][1] then
        pending[last][2] := pending[last][2] + sol[k + 5] * where[k][2];
      else
        Add(pending, [where[k][1], sol[k + 5] * where[k][2]]);
      fi;
    od;
    pending := Filtered(pending, pair -> not IsZero(pair[2]));

    # a chain starts with a step which has a seed, and takes each of the
    # remaining steps which keeps Q when it is tried
    chains := [];
    while pending <> [] do
      ch := fail;
      for k in [1 .. Length(pending)] do
        ch := newChain(pending[k][1], pending[k][2]);
        if ch <> fail then
          Remove(pending, k);
          break;
        fi;
      od;
      if ch = fail then
        # D g^i = D_1 g^i + (D - D_1) g^i for a random D_1 in L_i, so that
        # both can start a chain, or else a chain starting with a step
        # E g^j which takes D g^i, leaving -E g^j
        pair := pending[1];
        for k in [1 .. 10] do
          D1 := Random(f) * pw[pair[1]].L[1] + Random(f) * pw[pair[1]].L[2]
                + Random(f) * pw[pair[1]].L[3];
          if not IsZero(D1) and not IsZero(pair[2] - D1)
             and newChain(pair[1], D1) <> fail
             and newChain(pair[1], pair[2] - D1) <> fail then
            break;
          fi;
          D1 := fail;
        od;
        if D1 <> fail then
          pending := Concatenation([[pair[1], D1], [pair[1], pair[2] - D1]],
                                   pending{[2 .. Length(pending)]});
          continue;
        fi;
        for k in [1 .. 20 * q] do
          j := Random(Filtered([1 .. N], j -> IsBound(pw[j])
                                         and j <> pair[1]));
          E := Random(f) * pw[j].L[1] + Random(f) * pw[j].L[2]
               + Random(f) * pw[j].L[3];
          ch := fail;
          if not IsZero(E) then
            ch := newChain(j, E);
          fi;
          if ch <> fail and newChain(j, -E) <> fail then
            st := stepFor(pair[1], pair[2], proj(ch.acc, pair[1]));
            if st <> fail then
              break;
            fi;
          fi;
          ch := fail;
        od;
        if ch = fail then
          return "no seed";
        fi;
        Add(ch.steps, st);
        AddRowVector(ch.acc, rowOf(pair[1], pair[2], d + N));
        pending[1] := [j, -E];
      fi;
      Add(chains, ch);
      repeat
        progress := false;
        rest := [];
        for pair in pending do
          st := stepFor(pair[1], pair[2], proj(ch.acc, pair[1]));
          if st = fail then
            Add(rest, pair);
          else
            Add(ch.steps, st);
            AddRowVector(ch.acc, rowOf(pair[1], pair[2], d + N));
            progress := true;
          fi;
        od;
        pending := rest;
      until not progress or pending = [];
    od;

    # Q is abelian: the product of the chains is rho(e, Y) for the sum Y
    # of the vectors they reach, and rho(e, Y) rho(e, w - Y) = rho(e, w),
    # where w - Y lies in U
    seeds := Sum(chains, ch -> ch.seed, ListWithIdenticalEntries(4, zero));
    for ch in chains do
      Unbind(ch.acc);
      for st in ch.steps do
        Unbind(st.D);
      od;
    od;
    return rec( chains := chains,
                rem := [sol[1], zero, sol[2], sol[3], sol[4], sol[5]]
                       - Concatenation([zero, zero], seeds) );
  end;

  res := rec( basis := Bn * B, roots := [], plans := rec(), rhos := rhos,
              fpow := 1 - j, beta0 := beta0, fixPow := fixPow, m := m,
              r := r );
  if IsBound(cyc.mu) then
    res.fixScale := fixVal^2 * cyc.mu;
  fi;
  for i in [1 .. N] do
    if IsBound(pw[i]) then
      res.roots[i] := rec( kind := pw[i].kind, j := pw[i].j, c := pw[i].c );
    fi;
  od;
  for name in RecNames(targets) do
    res.plans.(name) := plan(targets.(name));
    if IsString(res.plans.(name)) then
      return res.plans.(name);
    fi;
  od;
  return res;
end;

# The words of the GoingUp for the record <data> of
# RECOG.Omega_GoingUpData: <F> are generators with memory standing
# for the standard generators of H = Omega^+(6,q) and for g. Returns the
# standard generators of Omega(d,q) of type <type> relative to data.basis.
RECOG.Omega_GoingUpWords := function(f, d, type, data, F)
  local q, p, gamma, m, beta0, RF, id, RE, G, powers, power, times,
        radicals, radical, seed, Xs, X, links, link, element, trans, zE, zEi,
        T1, rho1, rho2, c, ci, cpow, centreT, ks, rhoX, rbb, rbf, rfb, rff,
        tp, up, sp, dp, tt, lo, ss, ssi, dl, W, Wi, PA, rba, rfa, rhoA, form,
        N, Wz, s, t, delta, w1, w2, zz, gh, alpha;

  q := Size(f);
  p := Characteristic(f);
  gamma := Z(q);
  m := data.m;
  beta0 := data.beta0;
  RF := RECOG.Omega_RootElements(F{[1 .. 7]}, 6, f);
  id := RF.one;
  RE := {kind, j, lambda} -> RECOG.Form_RootElement(RF, kind, j, lambda);
  G := F[8];

  # g^i for i > 0, kept
  powers := [G];
  power := function(i)
    local j;
    for j in [Length(powers) + 1 .. i] do
      powers[j] := powers[j - 1] * G;
    od;
    return powers[i];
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

  # rho(e, y) for y in U, which depends on the coordinates in S only, kept
  radicals := rec();
  radical := function(y)
    local w, key;
    w := [RECOG.Form_RootElementCode(RF, "See", 2, -y[3]),
          RECOG.Form_RootElementCode(RF, "Mj1", 2, y[4]),
          RECOG.Form_RootElementCode(RF, "See", 3, -y[5]),
          RECOG.Form_RootElementCode(RF, "Mj1", 3, y[6])];
    key := JoinStringsWithSeparator(List(w, c -> String(c[2])), "_");
    if not IsBound(radicals.(key)) then
      radicals.(key) := times(List(w, c -> c[1]));
    fi;
    return radicals.(key);
  end;
  # rho(e, s) for s in S, given by its coordinates
  seed := sig -> radical(Concatenation([Zero(f), Zero(f)], sig));

  # X_i = b_i^-1 g^i for b_i in H with p_i b_i = e, and X_j X_i^-1, kept;
  # X_0 = 1
  Xs := [];
  X := function(i)
    local b;
    if not IsBound(Xs[i]) then
      b := data.roots[i];
      Xs[i] := rec( word := times([RE(b.kind, b.j, b.c), power(i)]) );
      Xs[i].inverse := Xs[i].word^-1;
    fi;
    return Xs[i];
  end;
  links := rec();
  link := function(j, i)
    local key;
    if j = 0 then
      return X(i).inverse;
    fi;
    key := Concatenation(String(j), "_", String(i));
    if not IsBound(links.(key)) then
      links.(key) := X(j).word * X(i).inverse;
    fi;
    return links.(key);
  end;

  # rho(e, w) for a plan of RECOG.Omega_GoingUpData: with
  # h = b_i rho(e, y) b_i^-1, a chain is the conjugate of its seed by the
  # product of the X_i^-1 rho(e, y) X_i
  element := function(plan)
    local res, ch, K, last, st;
    res := [];
    for ch in plan.chains do
      K := id;
      last := 0;
      for st in ch.steps do
        K := times([K, link(last, st.i), radical(st.y)]);
        last := st.i;
      od;
      K := K * X(last).word;
      Add(res, K^-1 * seed(ch.seed) * K);
    od;
    Add(res, radical(plan.rem));
    return times(res);
  end;

  # the transporter z_p = s s' rho(e, f_1 - p), and rho_1, rho_2, c
  trans := name -> F[1] * F[4] * element(data.plans.(name));
  zE := trans("Z");
  zEi := zE^-1;
  T1 := trans("T1");
  rho2 := zEi * element(data.plans.rho2) * zE;

  # the transporters of the centres b_1, b_2, f_1 / beta0, f_2 / beta0,
  # P, P g, and the commutator rho(P_1, lambda P_2) of rho(P_1, lambda w)
  # and rho(P_2, y) (see RECOG.Omega_GoingUpData)
  centreT := [];
  centreT[5] := T1;
  centreT[6] := T1 * G;
  ks := rec();
  rhoX := function(name, lambda)
    local rr, T1, T2, R;
    rr := data.rhos.(name);
    T1 := centreT[rr.c1];
    T2 := centreT[rr.c2];
    if not IsBound(ks.(name)) then
      ks.(name) := T2^-1 * seed(rr.b) * T2;
    fi;
    R := T1^-1 * seed(lambda * rr.a) * T1;
    return R^-1 * ks.(name)^-1 * R * ks.(name);
  end;

  if IsBound(data.plans.rho1) then
    rho1 := T1^-1 * element(data.plans.rho1) * T1;
  else
    rho1 := rhoX("fix", data.fixScale);
  fi;
  if data.fixPow > 0 then
    rho1 := rho1^power(data.fixPow);
  fi;
  c := G * rho1 * rho2;
  ci := c^-1;
  cpow := function(k)
    if k >= 0 then
      return c^k;
    fi;
    return ci^-k;
  end;
  centreT[1] := zE;
  centreT[2] := zE * c;
  centreT[3] := trans("F") * cpow(data.fpow);
  centreT[4] := centreT[3] * c;

  rbb := lambda -> rhoX("bb", lambda);
  rbf := lambda -> rhoX("bf", lambda * beta0);
  rfb := lambda -> rhoX("fb", lambda * beta0);
  rff := lambda -> rhoX("ff", lambda * beta0^2);

  # the generators on the first two pairs, with the Weyl words
  # x(c) y(1/c) x(c) for Siegel transformations x(c) = rho(a, c b) and
  # y(c) = rho(a', c b')
  tp := rfb(-1);
  up := rbf(-1);
  sp := tp * up * tp;
  tt := rff(1);
  lo := rbb(1);
  ss := tt * lo * tt;
  ssi := ss^-1;
  if type = "O+" then
    dp := rfb(-gamma) * rbf(-gamma^-1) * rfb(-gamma) * sp^-1;
    dl := rff(gamma) * rbb(gamma^-1) * rff(gamma) * ssi;
    return [ss, tt, dl, sp, tp, dp, c];
  fi;

  # rho(b_1, lambda a_k) from rho(b_1, a_k), by a power for lambda in
  # GF(p), else by conjugation with diag(lambda, lambda^-1, lambda,
  # lambda^-1) on the first two pairs; rho(f_1, z) = rho(b_1, z)^(s s')
  PA := List([1 .. data.r],
             k -> zEi * element(data.plans.(Concatenation("A", String(k))))
                  * zE);
  W := ss * sp;
  Wi := W^-1;
  rba := function(k, lambda)
    local h;
    if IsOne(lambda) then
      return PA[k];
    elif lambda in GF(p) then
      return PA[k]^IntFFE(lambda);
    fi;
    h := rff(lambda) * rbb(lambda^-1) * rff(lambda) * ssi;
    return h^-1 * PA[k] * h;
  end;
  rfa := {k, lambda} -> Wi * rba(k, lambda) * W;
  rhoA := function(fun, z)
    return times(List(Filtered([1 .. data.r], k -> not IsZero(z[k])),
                      k -> fun(k, z[k])));
  end;
  form := RECOG.ClassicalForm(type, d, f);
  N := z -> -RECOG.FormQuadraticValue(form, Concatenation(
                ListWithIdenticalEntries(2 * m, Zero(f)), z));
  Wz := z -> rhoA(rfa, z) * rhoA(rba, -z / N(z)) * rhoA(rfa, z);
  if type = "O-" then
    w1 := [One(f), Zero(f)];
    w2 := [Zero(f), One(f)];
    t := rhoA(rfa, -w1);
    s := Wz(w1);
    if p = 2 then
      zz := RECOG.OrthogonalEta(q) * w1 + w2;
    else
      gh := Z(q^2);
      alpha := gh^((q + 1) / 2);
      zz := (gh + gh^q) / 2 * w1 + (gh - gh^q) / (2 * alpha) * w2;
    fi;
  else
    w1 := [One(f)];
    t := rhoA(rfa, -2 * w1);
    s := Wz(2 * w1);
    zz := 2 * gamma * w1;
  fi;
  delta := Wz(zz) * s^-1;
  return [s, t, delta, sp, c];
end;

# The GoingUp for orthogonal groups: as RECOG.Sp_GoingUp,
# for Omega(d,q) of type <type>, "O+", "O-" or "O", and a symmetric or
# quadratic form, with Omega^+(6,q) in place of Sp(4,q) and init.n = 6.
# With init.form the remaining rows of init.bas span U^perp, and init.form
# gives the form in that basis.
RECOG.Omega_GoingUp := function(G, type, init)
  local f, d, bas, basi, N, gm, data, words;

  f := DefaultFieldOfMatrixGroup(G);
  d := DimensionOfMatrixGroup(G);
  if d = 6 then
    return rec( slp := init.slp, bas := init.bas );
  fi;
  bas := MutableCopyMat(init.bas);
  ConvertToMatrixRep(bas, f);
  basi := bas^-1;

  N := RECOG.Omega_GoingUpPowers(d, Size(f));
  repeat
    gm := PseudoRandom(G);
    data := RECOG.Omega_GoingUpData(f, d, type, StripMemory(gm), bas, basi,
                                    N, init);
    if IsString(data) then
      Info(InfoRecog_ClassicalNatural, 3, "GoingUp: ", data);
    fi;
  until IsRecord(data);

  words := RECOG.Omega_GoingUpWords(f, d, type, data,
               GeneratorsWithMemory(ListWithIdenticalEntries(8, ())));
  return rec( slp := CompositionOfStraightLinePrograms(SLPOfElms(words),
                         IntegratedStraightLineProgram(
                             [init.slp, SLPOfElms([gm])])),
              bas := data.basis );
end;

#############################################################################
##
##  The root elements of orthogonal groups, for the GoingUp
##  above and the rewriting (see ../Rewrite.gi).
##
##  Omega contains no transvections. Its root elements are the Siegel
##  transformations
##     rho(x, y): z -> z + beta(z, y) x - beta(z, x) y - Q(y) beta(z, x) x
##  for singular x and y orthogonal to x ([EHNPR], Definition of Siegel
##  transformations), with rho(x, y) rho(x, y') = rho(x, y + y'),
##  rho(x, y)^h = rho(xh, yh) for isometries h, and rho(x, y) = rho(y, -x)
##  for singular y. The root elements See, Sff, M1j and Mj1 of ../GoingUp.gi
##  with eps = 1 and sigma the identity are Siegel transformations:
##  See(j, lambda) = rho(e_1, -lambda e_j), Sff(j, lambda) =
##  rho(f_1, -lambda f_j), M1j(j, lambda) = rho(f_1, -lambda e_j) and
##  Mj1(j, lambda) = rho(e_1, lambda f_j).
##
#############################################################################

# Root elements of Omega^+(<n>,q), q = Size(<f>), n >= 4, as words in
# the standard generators, in the record described in ../GoingUp.gi; <Y>
# are as for RECOG.Sp_RootElements. There are no components `Lf`, `Le`
# and `longUnit`, and `s'` is the standard generator of that name.
# With gamma = Z(q): t = Sff(2, -1) and t' = M1j(2, 1), and conjugation by
# delta^-k resp. delta'^-k multiplies their parameters by gamma^(2k); the
# gamma^(2k), 0 <= k < [GF(q):GF(p)], are a basis of GF(q) over GF(p).
# Conjugation by s maps Sff(2, lambda) to See(2, lambda), and conjugation
# by s' maps M1j(2, lambda) to Mj1(2, -lambda). The element v s'^-1 fixes
# the first pair and maps the j-th to the (j+1)-th for 2 <= j < m.
RECOG.Omega_RootElements := function(Y, n, f)
  local s, t, delta, sp, tp, deltap, v, ext, gamma, long, sff, m1j, res, j;

  s := Y[1];
  t := Y[2];
  delta := Y[3];
  sp := Y[4];
  tp := Y[5];
  deltap := Y[6];
  v := Y[7];
  ext := DegreeOverPrimeField(f);
  gamma := Z(Size(f));
  long := List([0 .. ext - 1], k -> gamma^(2 * k));
  sff := List([0 .. ext - 1], k -> t^(delta^-k));
  m1j := List([0 .. ext - 1], k -> tp^(deltap^-k));

  res := rec(
    f := f,
    Y := Y,
    one := s^0,
    s := s,
    t := t,
    ("s'") := sp,
    v := v,
    eps := One(f),
    conj := c -> c,
    torus := delta,
    torusDiag := [gamma, gamma^-1, gamma, gamma^-1],
    gamma := gamma,
    Sff := sff,
    See := List(sff, w -> w^s),
    M1j := m1j,
    Mj1 := List(m1j, w -> w^sp),
    bases := rec( Sff := Basis(f, -long), See := Basis(f, -long),
                  M1j := Basis(f, long), Mj1 := Basis(f, -long) ),
    conjugator := [],
    powers := rec( See := [], Sff := [], M1j := [], Mj1 := [] ),
  );

  res.shift := fail;
  res.conjugator[2] := res.one;
  if n >= 6 then
    res.shift := v * sp^-1;
    for j in [3 .. n / 2] do
      res.conjugator[j] := res.conjugator[j - 1] * res.shift;
    od;
  fi;
  return res;
end;
