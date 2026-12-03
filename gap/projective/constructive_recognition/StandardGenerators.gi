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
# over <f> = GF(q0^2), q0 odd, with alpha^q0 = -alpha: gamma^((q0+1)/2),
# gamma = Z(q0^2)
RECOG.UnitaryAlpha := function(f)
  local q0;
  q0 := RootInt(Size(f), 2);
  return Z(Size(f))^((q0 + 1) / 2);
end;

# An element h with h + h^frob = 1 for <form>, so that c = x h solves
# c + c^frob = x for x in the fixed field of frob: 1/2 in odd
# characteristic
RECOG.FormHalf := function(form)
  return One(form.field) / 2;
end;

# Whether the nonzero <x> in GF(<q>), q odd, is a square
RECOG.IsSquareFFE := {x, q} -> IsOne(x^((q - 1) / 2));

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
# which are the identity there. For SU, q = q0^2,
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
