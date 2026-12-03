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
##  them, of dimension d0 = 0, except for "SU" of odd degree (d0 = 1).
##
#############################################################################

# The Gram matrix, relative to a standard basis, of the standard form of
# type <type>, "Sp" or "SU", on GF(q)^<d>, q = Size(<f>): diag(J, ..., J,
# J0) with J = [[0,1],[-1,0]] for "Sp" and J = [[0,1],[1,0]] otherwise,
# and J0 the Gram matrix on the anisotropic part: [1] for "SU" of odd
# degree.
RECOG.ClassicalStandardForm := function(type, d, f)
  local eps, J, m, i;

  if not type in ["Sp", "SU"] then
    ErrorNoReturn("RECOG.ClassicalStandardForm: unsupported type ", type);
  fi;
  if type <> "SU" and IsOddInt(d) then
    ErrorNoReturn("RECOG.ClassicalStandardForm: <d> must be even");
  fi;

  # beta(f_i, e_i)
  if type = "Sp" then
    eps := -One(f);
  else
    eps := One(f);
  fi;
  m := QuoInt(d, 2);
  J := NullMat(d, d, f);
  for i in [1, 3 .. 2 * m - 1] do
    J[i, i + 1] := One(f);
    J[i + 1, i] := eps;
  od;
  if type = "SU" and IsOddInt(d) then
    J[d, d] := One(f);
  fi;
  ConvertToMatrixRep(J, f);
  return J;
end;

# Forms are records with components `gram`, `frob` and `field`, standing
# for the form beta(x, y) = x * gram * y^frob on row vectors over the
# finite field `field`, where y^frob raises each entry of y to the power
# frob: frob = 1 for a bilinear form, and frob = q0 for a sesquilinear form
# over GF(q0^2).
# All forms here are reflexive, beta(y, x) = eps * beta(x, y)^frob with
# eps = 1 or -1, as alternating and hermitian forms are.

# The standard form of type <type>, "Sp" or "SU", on GF(q)^<d>,
# q = Size(<f>), as a form record
RECOG.ClassicalForm := function(type, d, f)
  local frob;

  frob := 1;
  if type = "SU" then
    frob := RootInt(Size(f), 2);
  fi;
  return rec( gram := RECOG.ClassicalStandardForm(type, d, f),
              frob := frob, field := f );
end;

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
# alternating form, or a hermitian form in odd characteristic, where
# dual[i] = vecs[i] * form.gram. Returns a record
# with components `e`, `f`, `eJ` = e * form.gram, `fJ` and `drop`, two
# positions in <vecs> whose rows together with e and f span the span of
# <vecs>, or fail if
# the step finds no pair; it finds one if the span is non-degenerate of
# dimension at least 2.
RECOG.FormHyperbolicPairStep := function(form, vecs, dual)
  local conj, x, cx, a, lam, y, yJ, cy, b, c, e, eJ, j, ce, i, drop, bJ, f,
        fJ;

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
    if IsZero(b) then
      e := y;
      eJ := yJ;
      j := 2;
    else
      c := RootFFE(form.field, -a / b, form.frob + 1);
      e := x + c * y;
      eJ := dual[1] + c * yJ;
      j := 2;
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

# A hyperbolic pair [e, f] in the span of the rows <vecs> for <form>, as
# for RECOG.FormHyperbolicPairStep. Returns fail if the span contains none,
# that is, if the Gram matrix of <vecs> has rank less than 2.
RECOG.FormHyperbolicPair := function(form, vecs)
  local G, heads, step;

  # rows of vecs whose rows in G are a basis of the row space of G span a
  # complement of the radical, which is non-degenerate
  G := RECOG.FormGram(form, vecs);
  heads := SemiEchelonMat(TransposedMat(G)).heads;
  vecs := vecs{Filtered([1 .. Length(vecs)], i -> heads[i] <> 0)};
  step := RECOG.FormHyperbolicPairStep(form, vecs,
                                       List(vecs, v -> v * form.gram));
  if step = fail then
    return fail;
  fi;
  return [step.e, step.f];
end;

# A basis (w_1) of the anisotropic span of the rows <vecs>, a line, for
# the hermitian <form>, with beta(w_1, w_1) = 1, where
# dual[i] = vecs[i] * form.gram; or fail if there is none. Some multiple
# of any nonzero vector has that value, as the norm GF(q0^2) -> GF(q0) is
# onto.
RECOG.FormAnisotropicBasis := function(form, vecs, dual)
  local F, s;

  F := form.field;
  if Length(vecs) <> 1 or IsZero(dual[1] * RECOG.FormConjugate(form, vecs[1]))
     then
    return fail;
  fi;
  s := RootFFE(F, 1 / (dual[1] * RECOG.FormConjugate(form, vecs[1])),
               form.frob + 1);
  return [s * vecs[1]];
end;

# A standard basis (e_1, f_1, e_2, f_2, ..., w_1, ..., w_d0) of the span of
# the rows <vecs> for <form>, as for RECOG.FormHyperbolicPairStep and
# RECOG.FormAnisotropicBasis, or fail if the form is degenerate on that
# span, or its anisotropic part has no basis with the standard values
RECOG.FormStandardBasis := function(form, vecs)
  local dual, res, step, aniso, ce, cf, eps, keep, bf, be, i;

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

# Whether the nonzero <x> in GF(<q>), q odd, is a square
RECOG.IsSquareFFE := {x, q} -> IsOne(x^((q - 1) / 2));

# The form, as a form record, of type <type>, "SU", which the matrices
# <gens> over <f> preserve, and which is unique up to a scalar:
# g * gram * (g^frob)^T = gram for g in gens. It is hermitian.
RECOG.ClassicalInvariantForm := function(type, gens, f)
  local M, frob, F, Fq;

  M := GModuleByMats(gens, f);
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

# The standard generators of CL(<d>, q) of type <type> relative to the
# standard basis of GF(q)^<d>, q = Size(<f>), with gamma = Z(q) ([EHNPR],
# Definition of standard generators). For SL, for Sp and for SU with q
# odd, they are those of Leedham-Green and O'Brien [LGO09], Section 3,
# Table 1, relative to the basis order of [EHNPR], except u for SL and y,
# which are the identity there, and for SU with q even the same matrices
# as for q odd with alpha = 1. For SU, q = q0^2,
# alpha = RECOG.UnitaryAlpha(f) and gamma0 = gamma^(q0+1).
# Returns a record with the following components:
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

  if not type in ["SL", "Sp", "SU"] then
    ErrorNoReturn("RECOG.ClassicalStandardGenerators: unsupported type ",
                  type);
  fi;
  if type = "Sp" and IsOddInt(d) then
    ErrorNoReturn("RECOG.ClassicalStandardGenerators: <d> must be even");
  fi;

  gamma := Z(Size(f));
  m := QuoInt(d, 2);
  odd := [1, 3 .. 2 * m - 1];
  e := [2, 4 .. 2 * m];

  if type = "SU" then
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
  fi;
  ErrorNoReturn("RECOG.ClassicalStandardGeneratorNames: unsupported type ",
                type);
end;
