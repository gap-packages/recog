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
##  The parts of the GoingUp for classical groups in their natural
##  representation (see SL/GoingUp.gi) which do not depend on the type:
##  words for root elements.
##
#############################################################################

# The matrix acting as <M> on the first rows of the d x d identity and
# fixing the others
RECOG.GoingUpEmbed := function(M, d, f)
  local res;
  res := IdentityMat(d, f);
  res{[1 .. NrRows(M)]}{[1 .. NrRows(M)]} := M;
  ConvertToMatrixRep(res, f);
  return res;
end;

# The largest exponent whose power RECOG.GoingUpPower keeps; c < p, so
# larger bounds make the cache grow with p
RECOG.GoingUpPowerCacheBound := 1000;

# <powers>[1]^<c> for an integer c > 0, as the product of the
# powers[1]^(2^k) for the binary digits of c, so that the SLP of a word
# with memory computes each square once. powers[2] keeps them: twos[k] is
# powers[1]^(2^(k-1)), and cache[c] the result for
# c <= RECOG.GoingUpPowerCacheBound.
RECOG.GoingUpPower := function(powers, c)
  local store, keep, res, e, k;

  if not IsBound(powers[2]) then
    powers[2] := rec( twos := [powers[1]], cache := [] );
  fi;
  store := powers[2];
  keep := c <= RECOG.GoingUpPowerCacheBound;
  if keep and IsBound(store.cache[c]) then
    return store.cache[c];
  fi;

  res := fail;
  e := c;
  k := 1;
  while e > 0 do
    if k > Length(store.twos) then
      store.twos[k] := store.twos[k - 1]^2;
    fi;
    if IsOddInt(e) then
      if res = fail then
        res := store.twos[k];
      else
        res := res * store.twos[k];
      fi;
    fi;
    e := QuoInt(e, 2);
    k := k + 1;
  od;

  if keep then
    store.cache[c] := res;
  fi;
  return res;
end;

# A table of the words of one root group for RECOG.GoingUpRootWordCode, with
# <words>[k] the root element for the k-th basis vector: `powers[k]` is a
# list for RECOG.GoingUpPower, and `words` keeps the root elements built
# so far by the code of their parameter, so that each is one node of the
# SLP however often it is used.
RECOG.GoingUpRootTable := words -> rec( powers := List(words, y -> [y]),
                                        words := rec() );

# The root element for <lambda> in GF(q), as the product of the
# words[k]^c_k for the coefficients c_k of lambda in <basis>, a basis of
# GF(q) or a subspace over GF(p), with the words of the table <table> of
# RECOG.GoingUpRootTable. Root elements in one root group are additive in
# lambda. Factors with c_k = 0 are left out, and <one> stands for
# lambda = 0. Returns the word and a code of lambda, an integer in
# [0 .. q-1] which is 0 for lambda = 0 only: 1 + LogFFE(lambda, z) for z
# the primitive root of the field of the basis vectors, or, for fields
# larger than GAP's internal ones, c_1 + c_2 p + c_3 p^2 + ...
RECOG.GoingUpRootWordCode := function(table, basis, lambda, one)
  local coeffs, p, code, res, k, y;

  if IsZero(lambda) then
    return [one, 0];
  fi;
  if not IsBound(table.root) then
    table.root := PrimitiveRoot(DefaultField(BasisVectors(basis)));
  fi;
  coeffs := fail;
  if IsInternalRep(lambda) then
    code := LogFFE(lambda, table.root) + 1;
  else
    coeffs := List(Coefficients(basis, lambda), IntFFE);
    p := Characteristic(lambda);
    code := 0;
    for k in [Length(coeffs), Length(coeffs) - 1 .. 1] do
      code := code * p + coeffs[k];
    od;
  fi;

  if not IsBound(table.words.(code)) then
    if coeffs = fail then
      coeffs := List(Coefficients(basis, lambda), IntFFE);
    fi;
    res := fail;
    for k in [1 .. Length(coeffs)] do
      if coeffs[k] = 0 then
        continue;
      fi;
      y := RECOG.GoingUpPower(table.powers[k], coeffs[k]);
      if res = fail then
        res := y;
      else
        res := res * y;
      fi;
    od;
    table.words.(code) := res;
  fi;
  return [table.words.(code), code];
end;
