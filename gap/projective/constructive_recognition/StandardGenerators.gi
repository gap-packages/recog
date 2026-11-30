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
##  Standard bases and standard generators of classical groups, as in
##  [EHNPR] (see GoingDown.gi), Section 'Standard generators and stingray
##  embeddings'. A standard basis is ordered
##  (e_1, f_1, e_2, f_2, ..., e_m, f_m, w_1, ..., w_d0), with hyperbolic
##  pairs (e_i, f_i) and an anisotropic part <w_1, ..., w_d0> orthogonal to
##  them, of dimension d0 = 0, except for the orthogonal types "O-"
##  (d0 = 2) and "O" (odd degree, d0 = 1), and "SU" of odd degree (d0 = 1);
##  "O+" has d0 = 0.
##
##  For orthogonal groups, the classical group is Omega. In odd
##  characteristic the quadratic form Q is determined by its polar form
##  beta, Q(x) = beta(x, x)/2, and the code works with beta alone. In
##  characteristic 2, beta is alternating, and form records also carry Q
##  (see RECOG.FormQuadraticValue); there only the types "O+" and "O-" are
##  supported, as Omega(d,q) of odd degree acts reducibly ([EHNPR],
##  'Algorithmic conventions').
##
#############################################################################

# The types of orthogonal groups, by the sign of the form
RECOG.OrthogonalTypes := ["O+", "O-", "O"];

# The type of the classical groups which act on the span of the first n
# vectors of a standard basis of type <type>, n < d even: "O+" for the
# orthogonal types, which [EHNPR] calls the type of a prefix
RECOG.ClassicalPrefixType := function(type)
  if type in RECOG.OrthogonalTypes then
    return "O+";
  fi;
  return type;
end;

# The Gram matrix, relative to a standard basis, of the standard form of
# type <type> on GF(q)^<d>, q = Size(<f>): diag(J, ..., J, J0) with
# J = [[0,1],[-1,0]] for "Sp" and J = [[0,1],[1,0]] otherwise, and J0 the
# Gram matrix on the anisotropic part: [-1/2] for "O", that is,
# Q(w_1) = -1/4, diag(-2, 2 gamma), gamma = Z(q), for "O-", that is,
# Q(w_1) = -1 and Q(w_2) = gamma, and [1] for "SU" of odd degree. For "O-"
# and q even, J0 = [[0,eta],[eta,0]], the polar form of Q(w_1) = 1,
# Q(w_2) = gamma, with eta = RECOG.OrthogonalEta(q). Type "SL" has no
# form; its standard scalar product has Gram matrix the identity.
RECOG.ClassicalStandardForm := function(type, d, f)
  local eps, J, m, i;

  if type = "SL" then
    return IdentityMat(d, f);
  fi;
  if not type in Concatenation(["Sp", "SU"], RECOG.OrthogonalTypes) then
    ErrorNoReturn("RECOG.ClassicalStandardForm: unsupported type ", type);
  fi;
  if type = "O" and IsEvenInt(Size(f)) then
    ErrorNoReturn("RECOG.ClassicalStandardForm: \"O\" needs odd q");
  fi;
  if type = "O" and IsEvenInt(d) then
    ErrorNoReturn("RECOG.ClassicalStandardForm: <d> must be odd");
  elif not type in ["O", "SU"] and IsOddInt(d) then
    ErrorNoReturn("RECOG.ClassicalStandardForm: <d> must be even");
  fi;

  # beta(f_i, e_i)
  if type = "Sp" then
    eps := -One(f);
  else
    eps := One(f);
  fi;
  m := QuoInt(d, 2);
  if type = "O-" then
    m := m - 1;
  fi;
  J := NullMat(d, d, f);
  for i in [1, 3 .. 2 * m - 1] do
    J[i, i + 1] := One(f);
    J[i + 1, i] := eps;
  od;
  if type = "O" then
    J[d, d] := -One(f) / 2;
  elif type = "SU" and IsOddInt(d) then
    J[d, d] := One(f);
  elif type = "O-" and IsEvenInt(Size(f)) then
    J[d - 1, d] := RECOG.OrthogonalEta(Size(f));
    J[d, d - 1] := J[d - 1, d];
  elif type = "O-" then
    J[d - 1, d - 1] := -2 * One(f);
    J[d, d] := 2 * Z(Size(f));
  fi;
  ConvertToMatrixRep(J, f);
  return J;
end;

# eta = h + h^q for the primitive element h = Z(q^2) of GF(q^2), an element
# of GF(q) ([EHNPR], Definition of the field constants)
RECOG.OrthogonalEta := q -> Z(q^2) + Z(q^2)^q;

# The upper triangular matrix A with Q(x) = x A x^T for the standard
# quadratic form Q of the orthogonal type <type>, "O+" or "O-", on
# GF(q)^<d>, q = Size(<f>) even: A + A^T is RECOG.ClassicalStandardForm,
# and the diagonal holds the values Q(e_i) = Q(f_i) = 0, and Q(w_1) = 1 and
# Q(w_2) = gamma = Z(q) for "O-"
RECOG.ClassicalStandardQuadraticForm := function(type, d, f)
  local m, A, i;

  m := d / 2;
  if type = "O-" then
    m := m - 1;
  fi;
  A := NullMat(d, d, f);
  for i in [1, 3 .. 2 * m - 1] do
    A[i, i + 1] := One(f);
  od;
  if type = "O-" then
    A[d - 1, d - 1] := One(f);
    A[d - 1, d] := RECOG.OrthogonalEta(Size(f));
    A[d, d] := Z(Size(f));
  fi;
  ConvertToMatrixRep(A, f);
  return A;
end;

# Forms are records with components `gram`, `frob` and `field`, standing
# for the form beta(x, y) = x * gram * y^frob on row vectors over the
# finite field `field`, where y^frob raises each entry of y to the power
# frob: frob = 1 for a bilinear form, and frob = q0 for a sesquilinear form
# over GF(q0^2).
# All forms here are reflexive, beta(y, x) = eps * beta(x, y)^frob with
# eps = 1 or -1, as alternating, hermitian and symmetric forms are.
# A quadratic form Q in characteristic 2 has the further component `quad`,
# an upper triangular matrix A with Q(x) = x A x^T, and gram = A + A^T is
# its polar form.

# The standard form of type <type>, "Sp", "SU" or an orthogonal type, on
# GF(q)^<d>, q = Size(<f>), as a form record
RECOG.ClassicalForm := function(type, d, f)
  local frob, res;

  frob := 1;
  if type = "SU" then
    frob := RootInt(Size(f), 2);
  fi;
  res := rec( gram := RECOG.ClassicalStandardForm(type, d, f),
              frob := frob, field := f );
  if type in RECOG.OrthogonalTypes and IsEvenInt(Size(f)) then
    res.quad := RECOG.ClassicalStandardQuadraticForm(type, d, f);
  fi;
  return res;
end;

# Q(<x>) for the symmetric or quadratic form <form>: beta(x, x)/2 in odd
# characteristic
RECOG.FormQuadraticValue := function(form, x)
  if IsBound(form.quad) then
    return x * form.quad * x;
  fi;
  return x * form.gram * x / 2;
end;

# The upper triangular matrix A with x A x^T = x <B> x^T for all x
RECOG.UpperTriangularForm := function(B)
  local A, n, i, j;

  A := MutableCopyMat(B);
  n := NrRows(A);
  for i in [1 .. n] do
    for j in [i + 1 .. n] do
      A[i, j] := A[i, j] + A[j, i];
      A[j, i] := Zero(A[j, i]);
    od;
  od;
  return A;
end;

# The restriction of <form> to the span of the rows of <M>, relative to
# them, as a form record
RECOG.FormRestriction := function(form, M)
  local res;

  res := rec( gram := RECOG.FormGram(form, M), frob := form.frob,
              field := form.field );
  if IsBound(form.quad) then
    res.quad := RECOG.UpperTriangularForm(M * form.quad * TransposedMat(M));
    ConvertToMatrixRep(res.quad, form.field);
  fi;
  return res;
end;

# A solution x in <f> of x^2 + x = <r>, for <f> of characteristic 2, or
# fail if there is none, that is, if the trace of r over GF(2) is 1. The
# map x -> x^2 + x is GF(2)-linear with kernel GF(2).
RECOG.ArtinSchreierRoot := function(r, f)
  local B, M, c;

  if IsZero(r) then
    return Zero(f);
  fi;
  B := CanonicalBasis(f);
  M := List(BasisVectors(B), b -> Coefficients(B, b^2 + b));
  c := SolutionMat(M, Coefficients(B, r));
  if c = fail then
    return fail;
  fi;
  return c * BasisVectors(B);
end;

# The square root of <x> in a field of order <q>, a power of 2
RECOG.SqrtFFE2 := {x, q} -> x^(q / 2);

# The vector or matrix <v> with its entries raised to the power form.frob,
# compressed: products of plain lists are slow
RECOG.FormConjugate := function(form, v)
  local res;

  if form.frob = 1 then
    return v;
  elif IsMatrix(v) then
    res := List(v, r -> List(r, c -> c^form.frob));
    ConvertToMatrixRep(res, form.field);
    return res;
  fi;
  res := List(v, c -> c^form.frob);
  ConvertToVectorRep(res, form.field);
  return res;
end;

RECOG.FormValue := {form, x, y} -> x * form.gram * RECOG.FormConjugate(form, y);

# The constant alpha of [EHNPR] (Definition of the field constants) for SU
# over <f> = GF(q0^2), with alpha^q0 = -alpha: gamma^((q0+1)/2) for q0 odd
# and 1 for q0 even, gamma = Z(q0^2)
RECOG.UnitaryAlpha := function(f)
  local q0;
  q0 := RootInt(Size(f), 2);
  if IsEvenInt(q0) then
    return One(f);
  fi;
  return Z(Size(f))^((q0 + 1) / 2);
end;

# An element h with h + h^frob = 1 for <form>, so that c = x h solves
# c + c^frob = x for x in the fixed field of frob: 1/2 in odd
# characteristic, and gamma/(gamma + gamma^q0), gamma = Z(q0^2), for a
# hermitian form in characteristic 2
RECOG.FormHalf := function(form)
  local f, gamma;

  f := form.field;
  if IsOddInt(Size(f)) then
    return One(f) / 2;
  elif form.frob = 1 then
    ErrorNoReturn("RECOG.FormHalf: no such element for a bilinear form in ",
                  "characteristic 2");
  fi;
  gamma := Z(Size(f));
  return gamma / (gamma + gamma^form.frob);
end;

# The Gram matrix of the rows of <M>
RECOG.FormGram := {form, M} ->
    M * form.gram * TransposedMat(RECOG.FormConjugate(form, M));

# A hyperbolic pair [e, f], beta(e, e) = beta(f, f) = 0 and
# beta(e, f) = 1, in the span of the rows <vecs> for <form>, an
# alternating form, or a hermitian or symmetric form in odd
# characteristic, where dual[i] = vecs[i] * form.gram. Returns a record
# with components `e`, `f`, `eJ` = e * form.gram, `fJ` and `drop`, two
# positions in <vecs> whose rows together with e and f span the span of
# <vecs>, or fail if
# the step finds no pair; it finds one if the span is non-degenerate of
# dimension at least 2, except for a symmetric form on an anisotropic
# span, of dimension at most 2.
RECOG.FormHyperbolicPairStep := function(form, vecs, dual)
  local conj, x, cx, a, lam, y, yJ, cy, b, c, e, eJ, j, z, zJ, s, t, k, ce,
        i, drop, bJ, f, fJ;

  if Length(vecs) < 2 then
    return fail;
  fi;
  conj := v -> RECOG.FormConjugate(form, v);

  # an isotropic vector e, and the position j of a row of <vecs> whose
  # coefficient in e is nonzero: x = vecs[1], or for y in <vecs[1], vecs[2]>
  # orthogonal to x, y or x + c y with c^(frob+1) = -beta(x, x) / beta(y, y)
  x := vecs[1];
  cx := conj(x);
  a := dual[1] * cx;
  if IsZero(a) then
    e := x;
    eJ := dual[1];
    j := 1;
  else
    lam := dual[2] * cx / a;
    y := vecs[2] - lam * x;
    yJ := dual[2] - lam * dual[1];
    cy := conj(y);
    b := yJ * cy;
    c := fail;
    if not IsZero(b) then
      c := RootFFE(form.field, -a / b, form.frob + 1);
    fi;
    if IsZero(b) then
      e := y;
      eJ := yJ;
      j := 2;
    elif c <> fail then
      e := x + c * y;
      eJ := dual[1] + c * yJ;
      j := 2;
    elif Length(vecs) < 3 then
      return fail;
    else
      # <x, y> is an anisotropic plane of a symmetric form, as the norm
      # c -> c^(frob+1) is onto for frob > 1. For z in <vecs[1], ...,
      # vecs[3]> orthogonal to x and y, the norm of z + s x + t y is
      # beta(z, z) + a s^2 + b t^2, and one of the s in GF(q) makes it 0
      # for some t ([DR], Remark 8.17)
      z := vecs[3] - (dual[3] * cx / a) * x - (dual[3] * cy / b) * y;
      zJ := dual[3] - (dual[3] * cx / a) * dual[1] - (dual[3] * cy / b) * yJ;
      c := zJ * conj(z);
      s := Zero(form.field);
      k := 0;
      repeat
        t := RootFFE(form.field, -(c + a * s^2) / b, 2);
        if t = fail then
          s := PrimitiveRoot(form.field)^k;
          k := k + 1;
        fi;
      until t <> fail;
      e := z + s * x + t * y;
      eJ := zJ + s * dual[1] + t * yJ;
      j := 3;
    fi;
  fi;
  ce := conj(e);

  # b with beta(b, e) <> 0, among the rows other than the j-th: one exists,
  # as e is isotropic and the span non-degenerate
  i := First([1 .. Length(vecs)], k -> k <> j and not IsZero(dual[k] * ce));
  if i = fail then
    return fail;
  fi;
  drop := [j, i];
  b := vecs[i];
  bJ := dual[i];

  # beta(e, c b) = c^frob beta(e, b), and f + c e with beta(e, f) = 1 has
  # norm beta(f, f) + c + eps c^frob, which is 0 for c = -beta(f, f) h,
  # h = RECOG.FormHalf(form); an alternating form, also in characteristic
  # 2, needs no correction
  c := (1 / (eJ * conj(b)))^form.frob;
  f := c * b;
  fJ := c * bJ;
  c := fJ * conj(f);
  if not IsZero(c) then
    c := c * RECOG.FormHalf(form);
    f := f - c * e;
    fJ := fJ - c * eJ;
  fi;
  return rec( e := e, f := f, eJ := eJ, fJ := fJ, drop := drop );
end;

# A singular vector e, Q(e) = 0, in the span of the rows <vecs> for the
# quadratic form <form> in characteristic 2, where dual[i] =
# vecs[i] * form.gram and qv[i] = Q(vecs[i]). Returns a record with
# components `e`, `eJ` = e * form.gram and `j`, a position at which e has
# the coefficient 1, or fail if the step finds none; it finds one if the
# span has dimension at least 3 or is not anisotropic. Either e = x =
# vecs[1], or e = z + s x for z orthogonal to x, as
# Q(z + s x) = Q(z) + s^2 Q(x); in a plane <x, y> with beta(x, y) = 1,
# Q(x + lam y) = Q(x) + lam + lam^2 Q(y) is 0 for lam = mu/Q(y),
# mu^2 + mu = Q(x) Q(y), if that has a solution.
RECOG.FormQuadSingularVector := function(form, vecs, dual, qv)
  local F, n, x, c, k, z, zJ, qz, j, lam, b, y, yJ, a, mu, s;

  F := form.field;
  n := Length(vecs);
  x := vecs[1];
  c := qv[1];
  if IsZero(c) then
    return rec( e := x, eJ := dual[1], j := 1 );
  elif n < 2 then
    return fail;
  fi;
  k := First([2 .. n], k -> IsZero(dual[1] * vecs[k]));
  if k <> fail then
    z := vecs[k];
    zJ := dual[k];
    qz := qv[k];
    j := k;
  elif n >= 3 then
    lam := (dual[1] * vecs[3]) / (dual[1] * vecs[2]);
    z := vecs[3] - lam * vecs[2];
    zJ := dual[3] - lam * dual[2];
    qz := qv[3] + lam^2 * qv[2] - lam * (dual[3] * vecs[2]);
    j := 3;
  else
    b := dual[1] * vecs[2];
    y := vecs[2] / b;
    yJ := dual[2] / b;
    a := qv[2] / b^2;
    if IsZero(a) then
      return rec( e := y, eJ := yJ, j := 2 );
    fi;
    mu := RECOG.ArtinSchreierRoot(a * c, F);
    if mu = fail then
      return fail;
    fi;
    lam := mu / a;
    return rec( e := x + lam * y, eJ := dual[1] + lam * yJ, j := 1 );
  fi;
  s := RECOG.SqrtFFE2(qz / c, Size(F));
  return rec( e := z + s * x, eJ := zJ + s * dual[1], j := j );
end;

# RECOG.FormHyperbolicPairStep for a quadratic form <form> in
# characteristic 2, with the hyperbolic pair singular for Q: Q(e) = Q(f) = 0
# and beta(e, f) = 1. <qv> holds the values Q(vecs[i]). The step finds a
# pair if the span is non-degenerate of dimension at least 3, or a
# hyperbolic plane.
RECOG.FormQuadHyperbolicPairStep := function(form, vecs, dual, qv)
  local n, sing, e, eJ, j, i, b, f, fJ, c;

  n := Length(vecs);
  if n < 2 then
    return fail;
  fi;
  sing := RECOG.FormQuadSingularVector(form, vecs, dual, qv);
  if sing = fail then
    return fail;
  fi;
  e := sing.e;
  eJ := sing.eJ;
  j := sing.j;

  # f = b / beta(e, b) for a row b other than the j-th with beta(e, b) <> 0,
  # which exists as the span is non-degenerate; f + Q(f) e is singular
  i := First([1 .. n], k -> k <> j and not IsZero(dual[k] * e));
  if i = fail then
    return fail;
  fi;
  b := dual[i] * e;
  f := vecs[i] / b;
  fJ := dual[i] / b;
  c := qv[i] / b^2;
  return rec( e := e, f := f + c * e, eJ := eJ, fJ := fJ + c * eJ,
              drop := [j, i] );
end;

# A hyperbolic pair [e, f] in the span of the rows <vecs> for <form>, as
# for RECOG.FormHyperbolicPairStep. Returns fail if the span contains none,
# that is, if the Gram matrix of <vecs> has rank less than 2, or the span
# modulo its radical is anisotropic.
RECOG.FormHyperbolicPair := function(form, vecs)
  local G, heads, step;

  # rows of vecs whose rows in G are a basis of the row space of G span a
  # complement of the radical, which is non-degenerate
  G := RECOG.FormGram(form, vecs);
  heads := SemiEchelonMat(TransposedMat(G)).heads;
  vecs := vecs{Filtered([1 .. Length(vecs)], i -> heads[i] <> 0)};
  if IsBound(form.quad) then
    step := RECOG.FormQuadHyperbolicPairStep(form, vecs,
                List(vecs, v -> v * form.gram),
                List(vecs, v -> RECOG.FormQuadraticValue(form, v)));
  else
    step := RECOG.FormHyperbolicPairStep(form, vecs,
                                         List(vecs, v -> v * form.gram));
  fi;
  if step = fail then
    return fail;
  fi;
  return [step.e, step.f];
end;

# A basis (w_1) or (w_1, w_2) of the anisotropic span of the rows <vecs>,
# of dimension 1 or 2, for the symmetric or hermitian <form>, with the values of
# the standard form on the anisotropic part (see
# RECOG.ClassicalStandardForm), where dual[i] = vecs[i] * form.gram; or
# fail if there is none. In dimension 1 that needs -2 beta(w, w) to be a
# square for w in <vecs>, which holds for one of the forms beta and
# gamma*beta; in dimension 2 any anisotropic plane has such a basis.
# For a hermitian form the anisotropic span is a line, and w_1 has
# beta(w_1, w_1) = 1, which some multiple of any nonzero vector has, as the
# norm GF(q0^2) -> GF(q0) is onto.
RECOG.FormAnisotropicBasis := function(form, vecs, dual)
  local F, x, a, y, b, s, k, t, w1, w2;

  F := form.field;
  if form.frob <> 1 then
    if Length(vecs) <> 1 or IsZero(dual[1] * RECOG.FormConjugate(form, vecs[1]))
       then
      return fail;
    fi;
    s := RootFFE(F, 1 / (dual[1] * RECOG.FormConjugate(form, vecs[1])),
                 form.frob + 1);
    return [s * vecs[1]];
  fi;
  if not Length(vecs) in [1, 2] then
    return fail;
  fi;
  x := vecs[1];
  a := dual[1] * x;
  if IsZero(a) then
    return fail;
  elif Length(vecs) = 1 then
    s := RootFFE(F, -1 / (2 * a), 2);
    if s = fail then
      return fail;
    fi;
    return [s * x];
  fi;

  # y orthogonal to x; w_1 = s x + t y of norm a s^2 + b t^2 = -2, which
  # one of the s in GF(q) admits, and w_2 a multiple of b t x - a s y
  y := vecs[2] - (dual[2] * x / a) * x;
  b := (dual[2] - (dual[2] * x / a) * dual[1]) * y;
  if IsZero(b) then
    return fail;
  fi;
  s := Zero(F);
  k := 0;
  repeat
    t := RootFFE(F, (-2 - a * s^2) / b, 2);
    if t = fail then
      s := PrimitiveRoot(F)^k;
      k := k + 1;
    fi;
  until t <> fail;
  w1 := s * x + t * y;
  # w_2 has norm -2 a b, and -a b is a non-square as the plane is
  # anisotropic
  w2 := RootFFE(F, -Z(Size(F)) / (a * b), 2);
  if w2 = fail then
    return fail;
  fi;
  w2 := w2 * (b * t * x - a * s * y);
  return [w1, w2];
end;

# RECOG.FormAnisotropicBasis for a quadratic form <form> in characteristic
# 2, where qv[i] = Q(vecs[i]): a basis (w_1, w_2) of the anisotropic plane
# spanned by <vecs> with Q(w_1) = 1, beta(w_1, w_2) = eta and
# Q(w_2) = gamma (see RECOG.ClassicalStandardQuadraticForm), or fail. With
# beta(w_1, y) = 1, w_2 = eta (k w_1 + y) has
# Q(w_2) = eta^2 (k^2 + k + Q(y)), which is gamma for a solution k of
# k^2 + k = gamma/eta^2 + Q(y); one exists as any two anisotropic planes
# are isometric.
RECOG.FormQuadAnisotropicBasis := function(form, vecs, dual, qv)
  local F, q, eta, r, w1, w1J, b, y, k;

  F := form.field;
  q := Size(F);
  if Length(vecs) <> 2 or IsZero(qv[1]) then
    return fail;
  fi;
  r := RECOG.SqrtFFE2(qv[1], q);
  w1 := vecs[1] / r;
  w1J := dual[1] / r;
  b := w1J * vecs[2];
  if IsZero(b) then
    return fail;
  fi;
  y := vecs[2] / b;
  eta := RECOG.OrthogonalEta(q);
  k := RECOG.ArtinSchreierRoot(Z(q) / eta^2 + qv[2] / b^2, F);
  if k = fail then
    return fail;
  fi;
  return [w1, eta * (k * w1 + y)];
end;

# A standard basis (e_1, f_1, e_2, f_2, ..., w_1, ..., w_d0) of the span of
# the rows <vecs> for <form>, as for RECOG.FormHyperbolicPairStep and
# RECOG.FormAnisotropicBasis, or fail if the form is degenerate on that
# span, or its anisotropic part has no basis with the standard values
RECOG.FormStandardBasis := function(form, vecs)
  local dual, res, step, aniso, ce, cf, eps, keep, bf, be, i;

  if IsBound(form.quad) then
    return RECOG.FormQuadStandardBasis(form, vecs);
  fi;
  vecs := ShallowCopy(vecs);
  dual := List(vecs, v -> v * form.gram);
  res := [];
  while vecs <> [] do
    step := RECOG.FormHyperbolicPairStep(form, vecs, dual);
    if step = fail then
      aniso := RECOG.FormAnisotropicBasis(form, vecs, dual);
      if aniso = fail then
        return fail;
      fi;
      return Concatenation(res, aniso);
    fi;
    Append(res, [step.e, step.f]);

    # project the other rows onto the orthogonal complement of <e, f>:
    # x - beta(x, f) e - eps beta(x, e) f, eps = beta(f, e)
    ce := RECOG.FormConjugate(form, step.e);
    cf := RECOG.FormConjugate(form, step.f);
    eps := step.fJ * ce;
    keep := Difference([1 .. Length(vecs)], step.drop);
    vecs := vecs{keep};
    dual := dual{keep};
    for i in [1 .. Length(vecs)] do
      bf := dual[i] * cf;
      be := eps * (dual[i] * ce);
      vecs[i] := vecs[i] - bf * step.e - be * step.f;
      dual[i] := dual[i] - bf * step.eJ - be * step.fJ;
    od;
  od;
  return res;
end;

# RECOG.FormStandardBasis for a quadratic form <form> in characteristic 2.
# The projection x' = x + beta(x, f) e + beta(x, e) f of a row onto the
# orthogonal complement of the pair has Q(x') = Q(x) + beta(x, e) beta(x, f).
RECOG.FormQuadStandardBasis := function(form, vecs)
  local dual, qv, res, step, aniso, keep, bf, be, i;

  vecs := ShallowCopy(vecs);
  dual := List(vecs, v -> v * form.gram);
  qv := List(vecs, v -> RECOG.FormQuadraticValue(form, v));
  res := [];
  while vecs <> [] do
    step := RECOG.FormQuadHyperbolicPairStep(form, vecs, dual, qv);
    if step = fail then
      aniso := RECOG.FormQuadAnisotropicBasis(form, vecs, dual, qv);
      if aniso = fail then
        return fail;
      fi;
      return Concatenation(res, aniso);
    fi;
    Append(res, [step.e, step.f]);

    keep := Difference([1 .. Length(vecs)], step.drop);
    vecs := vecs{keep};
    dual := dual{keep};
    qv := qv{keep};
    for i in [1 .. Length(vecs)] do
      bf := dual[i] * step.f;
      be := dual[i] * step.e;
      vecs[i] := vecs[i] + bf * step.e + be * step.f;
      dual[i] := dual[i] + bf * step.eJ + be * step.fJ;
      qv[i] := qv[i] + be * bf;
    od;
  od;
  return res;
end;

# Whether the nonzero <x> in GF(<q>), q odd, is a square
RECOG.IsSquareFFE := {x, q} -> IsOne(x^((q - 1) / 2));

# The type, an element of RECOG.OrthogonalTypes, of the restriction of the
# symmetric form <form> to the span of the rows <vecs>, which must be
# non-degenerate: of dimension n even, it is "O+" if and only if
# (-1)^(n/2) times the determinant of its Gram matrix is a square
# ([LGO09], Lemma 2.3, see [EHNPR], 'GoingDown algorithm')
RECOG.FormOrthogonalType := function(form, vecs)
  local n, det;

  n := Length(vecs);
  if IsOddInt(n) then
    return "O";
  elif IsBound(form.quad) then
    return RECOG.FormQuadOrthogonalType(form, vecs);
  fi;
  det := (-1)^(n / 2) * DeterminantMat(RECOG.FormGram(form, vecs));
  if RECOG.IsSquareFFE(det, Size(form.field)) then
    return "O+";
  fi;
  return "O-";
end;

# RECOG.FormOrthogonalType for a quadratic form <form> in characteristic 2
# and an even number of rows <vecs>: "O+" if and only if the Arf invariant
# sum Q(x_i) Q(y_i), for a symplectic basis (x_i, y_i) of the span, has
# trace 0 over GF(2), that is, lies in {k^2 + k} (Taylor, The geometry of
# the classical groups, 1992, p. 140). The projection
# z' = z + beta(z, y) x + beta(z, x) y onto the complement of a pair with
# beta(x, y) = 1 has Q(z') = Q(z) + a^2 Q(x) + b^2 Q(y) + a b,
# a = beta(z, y), b = beta(z, x).
RECOG.FormQuadOrthogonalType := function(form, vecs)
  local dual, qv, arf, i, c, y, yJ, qy, keep, a, b;

  vecs := ShallowCopy(vecs);
  dual := List(vecs, v -> v * form.gram);
  qv := List(vecs, v -> RECOG.FormQuadraticValue(form, v));
  arf := Zero(form.field);
  while vecs <> [] do
    i := First([2 .. Length(vecs)], k -> not IsZero(dual[1] * vecs[k]));
    if i = fail then
      ErrorNoReturn("RECOG.FormQuadOrthogonalType: the form is degenerate");
    fi;
    c := dual[1] * vecs[i];
    y := vecs[i] / c;
    yJ := dual[i] / c;
    qy := qv[i] / c^2;
    arf := arf + qv[1] * qy;

    keep := Difference([2 .. Length(vecs)], [i]);
    for i in keep do
      a := dual[i] * y;
      b := dual[i] * vecs[1];
      qv[i] := qv[i] + a^2 * qv[1] + b^2 * qy + a * b;
      vecs[i] := vecs[i] + a * vecs[1] + b * y;
      dual[i] := dual[i] + a * dual[1] + b * yJ;
    od;
    vecs := vecs{keep};
    dual := dual{keep};
    qv := qv{keep};
  od;
  if RECOG.ArtinSchreierRoot(arf, form.field) <> fail then
    return "O+";
  fi;
  return "O-";
end;

# The form, as a form record, of type <type>, "Sp", "SU" or an orthogonal
# type, which the matrices <gens> over <f> preserve, and which is unique up
# to a scalar: g * gram * (g^frob)^T = gram for g in gens. For "SU" it is
# hermitian, and for "O" (odd degree) it is the multiple for which a
# standard basis exists: [EHNPR], 'Classical forms and classical groups',
# Lemma on standard bases. For even degree every multiple has one. For the
# orthogonal types and q even it is the quadratic form of
# RECOG.InvariantQuadraticForm.
RECOG.ClassicalInvariantForm := function(type, gens, f)
  local M, frob, F, Fq;

  M := GModuleByMats(gens, f);
  if type = "Sp" then
    return rec( gram := MTX.InvariantBilinearForm(M), frob := 1,
                field := f );
  elif type in RECOG.OrthogonalTypes then
    return RECOG.OrthogonalFormRecord(type, gens,
                                      MTX.InvariantBilinearForm(M), f);
  fi;
  if type <> "SU" then
    ErrorNoReturn("RECOG.ClassicalInvariantForm: unsupported type ", type);
  fi;

  # (F^frob)^T = c*F with c^(frob+1) = 1, so F + (F^frob)^T is hermitian
  # unless c = -1; then alpha*F is, for alpha^frob = -alpha, and for q even
  # F is
  frob := RootInt(Size(f), 2);
  F := MTX.InvariantSesquilinearForm(M);
  Fq := TransposedMat(List(F, r -> List(r, x -> x^frob)));
  if not IsZero(F + Fq) then
    F := F + Fq;
  elif IsOddInt(frob) then
    F := PrimitiveRoot(f)^((frob + 1) / 2) * F;
  fi;
  ConvertToMatrixRep(F, f);
  return rec( gram := F, frob := frob, field := f );
end;

# The form record of RECOG.ClassicalInvariantForm for the orthogonal type
# <type>, from a symmetric (q odd) or alternating (q even) Gram matrix <F>
# which <gens> preserve
RECOG.OrthogonalFormRecord := function(type, gens, F, f)
  local d, std, res;

  ConvertToMatrixRep(F, f);
  if IsEvenInt(Size(f)) then
    res := rec( gram := F, frob := 1, field := f,
                quad := RECOG.InvariantQuadraticForm(gens, F, f) );
    if res.quad = fail then
      ErrorNoReturn("RECOG.ClassicalInvariantForm: <gens> preserve no ",
                    "quadratic form");
    fi;
    return res;
  fi;
  d := NrRows(F);
  std := RECOG.ClassicalStandardForm(type, d, f);
  # for d odd, det(c F) = c^d det(F) lies in the square class of c det(F)
  if IsOddInt(d) and not RECOG.IsSquareFFE(
         DeterminantMat(F) / DeterminantMat(std), Size(f)) then
    F := PrimitiveRoot(f) * F;
    ConvertToMatrixRep(F, f);
  fi;
  return rec( gram := F, frob := 1, field := f );
end;

# Whether RECOG.ClassicalInvariantFormFromSubspace tries
# RECOG.ClassicalInvariantFormKrylov before the MeatAxe
RECOG.ClassicalInvariantForm_UseKrylov := true;

# The products of generators which RECOG.ClassicalInvariantFormKrylov
# tries after the generators. Over GF(2) and GF(3), a third to a half of
# these products in orthogonal groups are cyclic, and the generators of
# Sp(d,q) and Omega(e,d,q) in GAP are not; for a cyclic element, most
# vectors are cyclic.
RECOG.ClassicalInvariantFormKrylovProducts := 20;

# The form record of type <type> (see RECOG.ClassicalInvariantForm) which
# the matrices <gens> over <f> preserve, up to a scalar, or fail. The rows
# of <bas> are a basis of the natural module V; its first <n> rows span a
# subspace W on which the form has Gram matrix <gram> up to a scalar, and
# its other rows span the orthogonal complement of W. No MeatAxe: for v in
# W, the functional w -> beta(w, v) is known on the basis, and a Krylov
# basis B = (v, v h, ..., v h^(d-1)) of an element h, a generator or a
# product of generators, turns the invariance under h into a Toeplitz Gram
# matrix T = B F (B^frob)^T, determined by c_k = beta(v h^k, v):
#   beta(v h^i, v h^j) = c_(i-j) for i >= j, eps * c_(j-i)^frob for i < j,
# eps = -1 for "Sp" and 1 otherwise. The Gram matrix F returned is
# invariant under all of <gens>: under h, if it is a generator, by the
# recurrence of v h^d in B, under the others by g F (g^frob)^T = F. It is
# the form whenever <gens> act absolutely irreducibly, whatever <bas> is;
# a wrong <bas> leads to fail.
# If <quad> is not fail, for an orthogonal type and q even, it is the
# upper triangular matrix of the quadratic form Q on W relative to the
# first n rows of <bas>, with polar form <gram>, and the record has the
# component `quad` for V. As Q(v h^k) = Q(v),
#   Q(sum l_k v h^k) = Q(v) (sum l_k)^2 + l U l^T,
# U the strict upper triangle of T, which gives Q on the standard basis
# from the rows of B^-1. Q is invariant under h by Q(v h^d) = Q(v), under
# the others by the diagonal of g A g^T.
RECOG.ClassicalInvariantFormKrylov := function(type, gens, f, bas, n, gram,
                                              quad)
  local d, k, frob, conj, eps, basi, Y, hi, h, lambda, v, y, B, i, Binv,
        c, Z, T, a, s, F, g, t, U, Q, A;

  d := NrRows(bas);
  k := Length(gens);
  frob := 1;
  if type = "SU" then
    frob := RootInt(Size(f), 2);
  fi;
  conj := M -> RECOG.FormConjugate(rec( frob := frob, field := f ), M);
  eps := One(f);
  if type = "Sp" then
    eps := -One(f);
  fi;
  basi := Inverse(bas);
  if basi = fail then
    return fail;
  fi;
  # y . w = beta(w, v) = w F (v^frob)^T for v = lambda * bas{[1 .. n]} is
  # gram * lambda^frob on the first n rows of bas and 0 on the others
  Y := TransposedMat(basi{[1 .. d]}{[1 .. n]});

  for hi in [1 .. k + RECOG.ClassicalInvariantFormKrylovProducts] do
    if hi <= k then
      h := gens[hi];
    elif hi = k + 1 then
      h := Product(gens);
    else
      h := h * gens[(hi - k - 2) mod k + 1];
    fi;
    if hi = 1 then
      lambda := IdentityMat(n, f)[1];
    else
      lambda := Random(f^n);
    fi;
    v := lambda * bas{[1 .. n]};
    y := (gram * conj(lambda)) * Y;
    # v h^i = v for 0 < i < d leaves B singular
    B := [v];
    i := 1;
    repeat
      i := i + 1;
      B[i] := B[i - 1] * h;
    until i = d or B[i] = v;
    Binv := fail;
    if not IsZero(v) and B[i] <> v then
      ConvertToMatrixRep(B, f);
      Binv := Inverse(B);
    fi;
    if Binv = fail then
      continue;
    fi;

    # T is eps-hermitian, as the form must be, if c_0 = eps c_0^frob;
    # the form is alternating for "Sp" and in characteristic 2
    c := B * y;
    if c[1] <> eps * c[1]^frob or
       (frob = 1 and (type = "Sp" or IsEvenInt(Size(f)))
        and not IsZero(c[1])) then
      return fail;
    fi;
    # Z[p] = z_(d-p) with z_m the entry of T at (i, j), m = i - j
    Z := Concatenation(Reversed(c), List(c{[2 .. d]}, x -> eps * x^frob));
    T := List([0 .. d - 1], i -> Z{[d - i .. 2 * d - 1 - i]});
    ConvertToMatrixRep(T, f);

    # h has the matrix C in the basis B, with e_i C = e_(i+1) for i < d
    # and e_d C = a, v h^d = a B; C T (C^frob)^T = T holds in the rows
    # i, j < d by the Toeplitz form, and in the others by the following
    if hi <= k then
      a := (B[d] * h) * Binv;
      s := a * T;
      if s{[2 .. d]} <> T[d]{[1 .. d - 1]} or s * conj(a) <> T[d, d] then
        return fail;
      fi;
    fi;

    F := Binv * T * TransposedMat(conj(Binv));
    for g in gens do
      if not IsIdenticalObj(g, h)
         and g * F * TransposedMat(conj(g)) <> F then
        return fail;
      fi;
    od;
    if quad = fail then
      return rec( gram := F, frob := frob, field := f );
    fi;

    t := lambda * quad * lambda;
    U := List([0 .. d - 1], i -> Concatenation(
                 ListWithIdenticalEntries(i + 1, Zero(f)),
                 Z{[d + 1 .. 2 * d - 1 - i]}));
    ConvertToMatrixRep(U, f);
    if hi <= k and t * Sum(a)^2 + a * U * a <> t then
      return fail;
    fi;
    Q := Binv * U;
    s := Binv * ListWithIdenticalEntries(d, One(f));
    A := List([1 .. d], i -> Concatenation(
                 ListWithIdenticalEntries(i - 1, Zero(f)),
                 [t * s[i]^2 + Q[i] * Binv[i]], F[i]{[i + 1 .. d]}));
    ConvertToMatrixRep(A, f);
    for g in gens do
      if not IsIdenticalObj(g, h) and
         ForAny([1 .. d], i -> (g[i] * A) * g[i] <> A[i, i]) then
        return fail;
      fi;
    od;
    return rec( gram := F, frob := 1, field := f, quad := A );
  od;
  return fail;
end;

# RECOG.ClassicalInvariantForm(<type>, <gens>, <f>), up to a scalar, from
# a basis <bas> whose first <n> rows span a subspace W with Gram matrix
# <gram>, up to a scalar, and whose other rows span the orthogonal
# complement of W: by RECOG.ClassicalInvariantFormKrylov, or the MeatAxe
# if that fails. <quad> is fail or, for an orthogonal type and q even,
# the quadratic form on W with polar form <gram>.
RECOG.ClassicalInvariantFormFromSubspace := function(type, gens, f, bas, n,
                                                     gram, quad)
  local form;

  form := fail;
  if RECOG.ClassicalInvariantForm_UseKrylov then
    form := RECOG.ClassicalInvariantFormKrylov(type, gens, f, bas, n, gram,
                                               quad);
  fi;
  if form = fail then
    Info(InfoRecog_ClassicalNatural, 2, "  invariant form by the MeatAxe");
    return RECOG.ClassicalInvariantForm(type, gens, f);
  elif type in RECOG.OrthogonalTypes and not IsBound(form.quad) then
    return RECOG.OrthogonalFormRecord(type, gens, form.gram, f);
  fi;
  return form;
end;

# RECOG.ClassicalInvariantForm(<type>, <gens>, <f>), up to a scalar, for
# "Sp" or an orthogonal type, from the result <down> of RECOG.GoingDown
# for the group generated by <gens>, or fail: the terminal group H acts on
# the span W of the first rows of down.bas, and fixes the span of the
# others, which is orthogonal to [W, H] = W if H acts irreducibly on W.
# The form on W comes from the MeatAxe in the terminal degree. If H is not
# absolutely irreducible on W, it is not the terminal group Omega^+-(8,q)
# of [EHNPR], and the result is fail: the callers restart GoingDown.
RECOG.ClassicalInvariantFormFromDescent := function(type, gens, f, down)
  local M, gram, quad;

  if not RECOG.ClassicalInvariantForm_UseKrylov then
    return RECOG.ClassicalInvariantForm(type, gens, f);
  fi;
  M := GModuleByMats(down.gens, f);
  if not MTX.IsAbsolutelyIrreducible(M) then
    Info(InfoRecog_ClassicalNatural, 2, "  terminal group not absolutely ",
         "irreducible, restart");
    return fail;
  fi;
  gram := MTX.InvariantBilinearForm(M);
  if gram = fail then
    return fail;
  fi;
  quad := fail;
  if type in RECOG.OrthogonalTypes and IsEvenInt(Size(f)) then
    ConvertToMatrixRep(gram, f);
    quad := RECOG.InvariantQuadraticForm(down.gens, gram, f);
  fi;
  return RECOG.ClassicalInvariantFormFromSubspace(type, gens, f, down.bas,
                                                  NrRows(gram), gram, quad);
end;

# The upper triangular matrix A of the quadratic form Q(x) = x A x^T with
# polar form <F>, an alternating Gram matrix over <f> of characteristic 2,
# which the matrices <gens> preserve, or fail if there is none; it is
# unique if <gens> fix no nonzero vector of the dual space, for example if
# they act irreducibly. With U the strict upper triangle of F,
# Q(x) = x U x^T + (x . c)^2 for a vector c, whose squares are the diagonal
# of A. For g in gens, Q o g - Q is the square of a linear form, so it
# vanishes if it does on the basis vectors b_k: (b_k g U (b_k g)^T) +
# ((b_k g) . c + c_k)^2 = 0, that is, (g + 1) c = r_g with r_g[k] the
# square root of (b_k g) U (b_k g)^T.
RECOG.InvariantQuadraticForm := function(gens, F, f)
  local n, q, U, i, j, M, r, gU, c, A;

  n := NrRows(F);
  q := Size(f);
  U := NullMat(n, n, f);
  for i in [1 .. n] do
    for j in [i + 1 .. n] do
      U[i, j] := F[i, j];
    od;
  od;
  ConvertToMatrixRep(U, f);

  M := [];
  r := [];
  for i in [1 .. Length(gens)] do
    Append(M, gens[i] + One(gens[i]));
    gU := gens[i] * U;
    Append(r, List([1 .. n], k -> RECOG.SqrtFFE2(gU[k] * gens[i][k], q)));
  od;
  # M c = r for the column vector c
  c := SolutionMat(TransposedMat(M), r);
  if c = fail then
    return fail;
  fi;
  A := U;
  for i in [1 .. n] do
    A[i, i] := c[i]^2;
  od;
  return A;
end;

# The matrix which acts as <M> on the basis vectors with indices <idx> and
# fixes the other basis vectors of GF(q)^<d>
RECOG.EmbedBlock := function(d, f, idx, M)
  local g;
  g := IdentityMat(d, f);
  g{idx}{idx} := M * One(f);
  ConvertToMatrixRep(g, f);
  return g;
end;

# The signed cycle (x_1, ..., x_k)^sign on the basis vectors with indices
# <idx>: x_i -> x_(i+1) for i < k and x_k -> <sign> * x_1
RECOG.SignedCycle := function(d, f, idx, sign)
  local g, k, i;
  k := Length(idx);
  g := IdentityMat(d, f);
  for i in idx do
    g[i] := ZeroMutable(g[i]);
  od;
  for i in [1 .. k - 1] do
    g[idx[i], idx[i + 1]] := One(f);
  od;
  g[idx[k], idx[1]] := sign * One(f);
  ConvertToMatrixRep(g, f);
  return g;
end;

# The standard generators of Omega(<d>, q) of the orthogonal type <type>,
# q = Size(<f>), for RECOG.ClassicalStandardGenerators, as a record
# with the components named by RECOG.ClassicalStandardGeneratorNames. With
# gamma = Z(q), m the number of hyperbolic pairs and sign = (-1)^(m+1):
#  - "O+": on (e_1, f_1, e_2, f_2), s = [[0,0,0,-1],[0,0,-1,0],[0,1,0,0],
#    [1,0,0,0]], t = [[1,0,0,-1],[0,1,0,0],[0,1,1,0],[0,0,0,1]],
#    delta = diag(gamma, gamma^-1, gamma, gamma^-1), s' = (e_1, e_2)^-
#    (f_1, f_2)^-, t' = [[1,0,1,0],[0,1,0,0],[0,0,1,0],[0,-1,0,1]] and
#    delta' = diag(gamma, gamma^-1, gamma^-1, gamma)
#  - "O-": on (e_1, f_1, w_1, w_2), s = [[0,1,0,0],[1,0,0,0],[0,0,-1,0],
#    [0,0,0,1]], t = [[1,1,1,0],[0,1,0,0],[0,2,1,0],[0,0,0,1]] and delta =
#    [[gamma,0,0,0],[0,gamma^-1,0,0],[0,0,A,B],[0,0,C,A]], where for a
#    primitive element g of GF(q^2) with g^(q+1) = gamma and
#    a = g^((q+1)/2), A = (g^(q-1) + g^(1-q))/2,
#    B = (g^(q-1) - g^(1-q))/(2a) and C = gamma B. [LGO09], Section 3,
#    has B and C interchanged, a misprint ([EHNPR], Definition of the
#    field constants)
#  - "O-", q even: on (e_1, f_1, w_1, w_2), s = [[0,1,0,0],[1,0,0,0],
#    [0,0,1,0],[0,0,eta,1]], t = [[1,1,1,0],[0,1,0,0],[0,0,1,0],
#    [0,eta,0,1]] and delta = [[gamma,0,0,0],[0,gamma^-1,0,0],[0,0,1,a],
#    [0,0,eta,c]] with eta = g + g^q, a = g^-1 + g^-q and
#    c = g^(1-q) + g^(q-1) + 1 ([EHNPR], Definition of the field constants)
#  - "O": on (e_1, f_1, w_1), s = [[0,1,0],[1,0,0],[0,0,-1]],
#    t = [[1,1,2],[0,1,0],[0,1,1]] and delta = diag(gamma^2, gamma^-2, 1)
#  - u ("O-", "O"): (e_1, e_2)^-(f_1, f_2)^-, the identity for m = 1
#  - v: (e_1, ..., e_m)^sign (f_1, ..., f_m)^sign
RECOG.OrthogonalStandardGenerators := function(type, d, f)
  local q, gamma, m, sign, res, g, a, A, B, idx;

  q := Size(f);
  gamma := Z(q);
  m := QuoInt(d, 2);
  if type = "O-" then
    m := m - 1;
  fi;
  sign := (-1)^(m + 1);
  res := rec( v := RECOG.SignedCycle(d, f, [1, 3 .. 2 * m - 1], sign)
                   * RECOG.SignedCycle(d, f, [2, 4 .. 2 * m], sign) );

  if type = "O+" then
    if m < 2 then
      ErrorNoReturn("RECOG.OrthogonalStandardGenerators: \"O+\" needs ",
                    "<d> >= 4");
    fi;
    res.s := RECOG.EmbedBlock(d, f, [1 .. 4],
                 [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]);
    res.t := RECOG.EmbedBlock(d, f, [1 .. 4],
                 [[1, 0, 0, -1], [0, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]]);
    res.delta := RECOG.EmbedBlock(d, f, [1 .. 4],
                     DiagonalMat([gamma, gamma^-1, gamma, gamma^-1]));
    res.("s'") := RECOG.SignedCycle(d, f, [1, 3], -1)
                  * RECOG.SignedCycle(d, f, [2, 4], -1);
    res.("t'") := RECOG.EmbedBlock(d, f, [1 .. 4],
                      [[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0],
                       [0, -1, 0, 1]]);
    res.("delta'") := RECOG.EmbedBlock(d, f, [1 .. 4],
                          DiagonalMat([gamma, gamma^-1, gamma^-1, gamma]));
    return res;
  fi;

  res.u := One(res.v);
  if m >= 2 then
    res.u := RECOG.SignedCycle(d, f, [1, 3], -1)
             * RECOG.SignedCycle(d, f, [2, 4], -1);
  fi;
  if type = "O-" and IsEvenInt(q) then
    idx := [1, 2, d - 1, d];
    g := Z(q^2);
    a := RECOG.OrthogonalEta(q);
    res.s := RECOG.EmbedBlock(d, f, idx,
                 [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, a, 1]]);
    res.t := RECOG.EmbedBlock(d, f, idx,
                 [[1, 1, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, a, 0, 1]]);
    res.delta := RECOG.EmbedBlock(d, f, idx,
                     [[gamma, 0, 0, 0], [0, gamma^-1, 0, 0],
                      [0, 0, 1, g^-1 + g^-q], [0, 0, a, g^(1 - q) + g^(q - 1) + 1]]);
  elif type = "O-" then
    idx := [1, 2, d - 1, d];
    g := Z(q^2);
    a := g^((q + 1) / 2);
    A := (g^(q - 1) + g^(1 - q)) / 2;
    B := (g^(q - 1) - g^(1 - q)) / (2 * a);
    res.s := RECOG.EmbedBlock(d, f, idx,
                 [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]);
    res.t := RECOG.EmbedBlock(d, f, idx,
                 [[1, 1, 1, 0], [0, 1, 0, 0], [0, 2, 1, 0], [0, 0, 0, 1]]);
    res.delta := RECOG.EmbedBlock(d, f, idx,
                     [[gamma, 0, 0, 0], [0, gamma^-1, 0, 0],
                      [0, 0, A, B], [0, 0, gamma * B, A]]);
  else
    idx := [1, 2, d];
    res.s := RECOG.EmbedBlock(d, f, idx, [[0, 1, 0], [1, 0, 0], [0, 0, -1]]);
    res.t := RECOG.EmbedBlock(d, f, idx, [[1, 1, 2], [0, 1, 0], [0, 1, 1]]);
    res.delta := RECOG.EmbedBlock(d, f, idx,
                     DiagonalMat([gamma^2, gamma^-2, One(f)]));
  fi;
  return res;
end;

# The standard generators of CL(<d>, q) of type <type> relative to the
# standard basis of GF(q)^<d>, q = Size(<f>), with gamma = Z(q) ([EHNPR],
# Definition of standard generators). For SL, for Sp, for SU with q odd,
# and for the orthogonal types with q odd, they are
# those of Leedham-Green and O'Brien [LGO09], Section 3, Table 1, relative
# to the basis order of [EHNPR], except u for SL and y, which are the
# identity there; for "O+" and "O-" with q even, those of [DLGLO13]
# (doc/recog.bib), Lemma 2.2, with "O-" on the first pair, and for SU with
# q even the same matrices as for q odd with alpha = 1. For SU,
# q = q0^2, alpha = RECOG.UnitaryAlpha(f) and
# gamma0 = gamma^(q0+1). For the orthogonal types the components are those
# of RECOG.OrthogonalStandardGenerators and `all`; otherwise
# it returns a record with the following components:
#  - `s`, `t`, `delta`: [[0,1],[-1,0]], [[1,1],[0,1]] and
#    diag(gamma, gamma^-1) on (e_1, f_1); for "SU", [[0,alpha],
#    [alpha^-q0,0]], [[1,alpha],[0,1]] and diag(gamma0, gamma0^-1)
#  - `u` (not "SL"): (e_1, e_2)(f_1, f_2), the identity for d = 2
#  - `x`: for "Sp", the matrix [[1,0,0,0],[0,1,1,0],[0,0,1,0],[1,0,0,1]]
#    on (e_1, f_1, e_2, f_2); for "SU", [[1,0,1,0],[0,1,0,0],[0,0,1,0],
#    [0,-1,0,1]], and for d odd [[1,1,c],[0,1,-1],[0,0,1]] on
#    (e_1, w_1, f_1), c = -RECOG.FormHalf(form), so c + c^q0 = -1; for "SL"
#    and d even, the signed cycle
#    (e_1, f_1, e_2, f_2)^-; the identity if it does not fit
#  - `y` (only "SU"): diag(gamma, gamma^-q0, gamma^-1, gamma^q0) on
#    (e_1, f_1, e_2, f_2), the identity for d = 2, and for d odd
#    diag(gamma, gamma^(q0-1), gamma^-q0) on (e_1, w_1, f_1)
#  - `v`: (e_1, ..., e_m)(f_1, ..., f_m); for "SL" and d odd, the map
#    v_1 -> v_d, v_i -> -v_(i-1)
#  - `all`: the list of these, in the order of
#    RECOG.ClassicalStandardGeneratorNames
RECOG.ClassicalStandardGenerators := function(type, d, f)
  local gamma, m, odd, e, q0, alpha, gamma0, res, i;

  if not type in Concatenation(["SL", "Sp", "SU"], RECOG.OrthogonalTypes)
     then
    ErrorNoReturn("RECOG.ClassicalStandardGenerators: unsupported type ",
                  type);
  fi;
  if type in ["Sp", "O+", "O-"] and IsOddInt(d) then
    ErrorNoReturn("RECOG.ClassicalStandardGenerators: <d> must be even");
  elif type = "O" and IsEvenInt(d) then
    ErrorNoReturn("RECOG.ClassicalStandardGenerators: <d> must be odd");
  elif type = "O" and IsEvenInt(Size(f)) then
    ErrorNoReturn("RECOG.ClassicalStandardGenerators: \"O\" needs odd q");
  fi;

  gamma := Z(Size(f));
  m := QuoInt(d, 2);
  odd := [1, 3 .. 2 * m - 1];
  e := [2, 4 .. 2 * m];

  if type in RECOG.OrthogonalTypes then
    res := RECOG.OrthogonalStandardGenerators(type, d, f);
  elif type = "SU" then
    q0 := RootInt(Size(f), 2);
    alpha := RECOG.UnitaryAlpha(f);
    gamma0 := gamma^(q0 + 1);
    res := rec(
      s := RECOG.EmbedBlock(d, f, [1, 2], [[0, alpha], [alpha^-q0, 0]]),
      t := RECOG.EmbedBlock(d, f, [1, 2], [[1, alpha], [0, 1]]),
      delta := RECOG.EmbedBlock(d, f, [1, 2],
                                [[gamma0, 0], [0, gamma0^-1]]),
    );
  else
    res := rec(
      s := RECOG.EmbedBlock(d, f, [1, 2], [[0, 1], [-1, 0]]),
      t := RECOG.EmbedBlock(d, f, [1, 2], [[1, 1], [0, 1]]),
      delta := RECOG.EmbedBlock(d, f, [1, 2], [[gamma, 0], [0, gamma^-1]]),
    );
  fi;

  if type in ["Sp", "SU"] then
    res.u := One(res.s);
    res.x := One(res.s);
    res.y := One(res.s);
    if m >= 2 then
      res.u := RECOG.SignedCycle(d, f, [1, 3], 1)
               * RECOG.SignedCycle(d, f, [2, 4], 1);
    fi;
    if m >= 2 and type = "Sp" then
      res.x := RECOG.EmbedBlock(d, f, [1 .. 4],
                   [[1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 1, 0], [1, 0, 0, 1]]);
    elif type = "SU" and IsOddInt(d) then
      res.x := RECOG.EmbedBlock(d, f, [1, d, 2],
                   [[1, 1, -RECOG.FormHalf(RECOG.ClassicalForm("SU", d, f))],
                    [0, 1, -1], [0, 0, 1]]);
      res.y := RECOG.EmbedBlock(d, f, [1, d, 2],
                   DiagonalMat([gamma, gamma^(q0 - 1), gamma^-q0]));
    elif m >= 2 then
      res.x := RECOG.EmbedBlock(d, f, [1 .. 4],
                   [[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, -1, 0, 1]]);
      res.y := RECOG.EmbedBlock(d, f, [1 .. 4],
                   DiagonalMat([gamma, gamma^-q0, gamma^-1, gamma^q0]));
    fi;
    res.v := RECOG.SignedCycle(d, f, odd, 1) * RECOG.SignedCycle(d, f, e, 1);
  elif type = "SL" and IsEvenInt(d) then
    if d >= 4 then
      res.x := RECOG.SignedCycle(d, f, [1 .. 4], -1);
    else
      res.x := One(res.s);
    fi;
    res.v := RECOG.SignedCycle(d, f, odd, 1) * RECOG.SignedCycle(d, f, e, 1);
  elif type = "SL" then
    # v_1 -> v_d and v_i -> -v_(i-1) for i >= 2
    res.v := NullMat(d, d, f);
    res.v[1, d] := One(f);
    for i in [2 .. d] do
      res.v[i, i - 1] := -One(f);
    od;
    ConvertToMatrixRep(res.v, f);
    res.x := One(res.s);
  fi;

  res.all := List(RECOG.ClassicalStandardGeneratorNames(type), x -> res.(x));
  return res;
end;

# The names of the standard generators of type <type>, in the order of
# the component `all` of RECOG.ClassicalStandardGenerators
RECOG.ClassicalStandardGeneratorNames := function(type)
  if type = "SL" then
    return ["s", "t", "delta", "v", "x"];
  elif type = "Sp" then
    return ["s", "t", "delta", "u", "x", "v"];
  elif type = "SU" then
    return ["s", "t", "delta", "u", "v", "x", "y"];
  elif type = "O+" then
    return ["s", "t", "delta", "s'", "t'", "delta'", "v"];
  elif type in ["O-", "O"] then
    return ["s", "t", "delta", "u", "v"];
  fi;
  ErrorNoReturn("RECOG.ClassicalStandardGeneratorNames: unsupported type ",
                type);
end;
