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
##  representation (see SL/GoingUp.gi and Sp_OddChar/GoingUp.gi) which
##  the types share, and which the rewriting of SL/Rewrite.gi uses as
##  well: words for root elements and their products, and the eliminations
##  for the types with a form.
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

# The number b of consecutive slots per block of RECOG.GoingUpProduct in
# degree <n> over GF(<q>), with <k> parameters per slot: the q^(b k)
# products of a block must be few against the about n products on the
# same root elements. b = 0 turns the sharing off. Measured for q = 3, 9,
# 121 and n up to 1000.
RECOG.GoingUpBlockSize := {n, q, k} -> LogInt(n, q^k);

# A product of root words, built factor by factor, which shares the
# products of blocks of consecutive factors with all products built on
# the same <trie>, a record rec( next := rec() ) kept by the caller, as
# the four Russians method shares partial sums: the factors of a block
# follow a path of trie nodes, each holding the product so far, so a
# block met before costs one multiplication. A factor is given by its
# block number, an integer key unique for it among the root elements on
# the trie, and its word; the product starts with <one>, and factors
# identical to <one> are left out.
# `mul(block, key, y)` multiplies by y in that block, `mulPlain(y)` by y
# outside any block, and `word()` returns the product.
RECOG.GoingUpProduct := function(trie, one)
  local word, node, block, times, flush;

  word := one;
  node := fail;
  block := fail;
  times := function(y)
    if IsIdenticalObj(y, one) then
      return;
    elif IsIdenticalObj(word, one) then
      word := y;
    else
      word := word * y;
    fi;
  end;
  flush := function()
    if node <> fail then
      times(node.word);
      node := fail;
    fi;
  end;
  return rec(
    mul := function(blk, key, y)
      if node = fail or blk <> block then
        flush();
        node := trie;
        block := blk;
      fi;
      if not IsBound(node.next.(key)) then
        if IsIdenticalObj(node, trie) then
          node.next.(key) := rec( word := y, next := rec() );
        else
          node.next.(key) := rec( word := node.word * y, next := rec() );
        fi;
      fi;
      node := node.next.(key);
    end,
    mulPlain := function(y)
      flush();
      times(y);
    end,
    word := function()
      flush();
      return word;
    end );
end;

#############################################################################
##
##  Root elements and eliminations for the types with a form, so far Sp.
##
##  Vectors are rows of coordinates relative to a standard basis
##  (e_1, f_1, ..., e_m, f_m), so e_i and f_i have the indices 2i-1 and 2i.
##  beta is the form of RECOG.ClassicalStandardForm, beta(x, y) = x J y^sigma,
##  with beta(y, x) = eps beta(x, y)^sigma; for Sp, sigma is the identity
##  and eps = beta(f_i, e_i) = -1. For isotropic w, T(w, lambda) denotes
##  the transvection x -> x + lambda * beta(x, w) * w, an isometry if
##  lambda^sigma = -eps * lambda.
##
##  [EHNPR] (see GoingDown.gi) obtains words in standard generators Y for
##  elements of CL(n,q), such as the conjugators and transvections in
##  'Constructing the enlarged group', by constructive membership testing
##  (Costi, PhD thesis, Queen Mary, University of London, 2009). Here they
##  are products of the root elements of RECOG.Sp_RootElements and of a
##  torus element, found by elimination, which yields each word together
##  with its matrix.
##
##  The record R of root elements of CL(n,q), as words in standard
##  generators Y, has the following components:
##   - `f`, `Y`, `one`, and `s`, `t`, `u`, `v`: the field, Y, the identity
##     and the standard generators of these names
##   - `eps` and `conj`: eps and sigma
##   - `longUnit`: a nonzero parameter of T(e_1, .)
##   - `torus`: an element acting as diag(torusDiag) on the first basis
##     vectors and fixing the others, and `gamma`: torusDiag[1], a
##     primitive element of GF(q)
##   - for each kind of root element below, the component of that name, the
##     root elements kind(2, lambda) for lambda in the GF(p)-basis
##     bases.(kind) of their parameters
##   - `conjugator`: conjugator[j] maps e_2 to e_j and f_2 to f_j, and fixes
##     e_1, f_1, and `powers`: a cache for RECOG.Form_RootElement
##   - `trie`, `block`, `trieDegree`: the shared products of
##     RECOG.Form_Product, made by its first call
##  The root elements, for 2 <= j <= m = n/2, are
##   - Lf(lambda) = T(f_1, lambda): e_1 -> e_1 + lambda f_1;
##   - Le(lambda) = T(e_1, lambda): f_1 -> f_1 + eps lambda e_1;
##   - See(j, lambda): f_1 -> f_1 + lambda e_j,
##     f_j -> f_j - eps lambda^sigma e_1;
##   - Sff(j, lambda): e_1 -> e_1 + lambda f_j,
##     e_j -> e_j - eps lambda^sigma f_1;
##   - M1j(j, lambda): e_1 -> e_1 + lambda e_j,
##     f_j -> f_j - lambda^sigma f_1;
##   - Mj1(j, lambda): e_j -> e_j + lambda e_1,
##     f_1 -> f_1 - lambda^sigma f_j.
##
#############################################################################

# The root element <kind>(<j>, <lambda>) of <R>, as a word in R.Y, where
# <kind> is one of "Lf", "Le", "See", "Sff", "M1j", "Mj1", and <j> is
# ignored for "Lf" and "Le". R.powers.(kind)[j] is the table of
# RECOG.GoingUpRootTable for the conjugates of R.(kind) by
# R.conjugator[j], with j = 2 for the kinds without j. Returns the word
# and the code of RECOG.GoingUpRootWordCode.
RECOG.Form_RootElementCode := function(R, kind, j, lambda)
  local powers;

  if kind in ["Lf", "Le"] then
    j := 2;
  fi;
  powers := R.powers.(kind);
  if not IsBound(powers[j]) then
    if j = 2 then
      powers[j] := RECOG.GoingUpRootTable(R.(kind));
    else
      powers[j] := RECOG.GoingUpRootTable(
                       List(R.(kind), y -> y^R.conjugator[j]));
    fi;
  fi;
  return RECOG.GoingUpRootWordCode(powers[j], R.bases.(kind), lambda, R.one);
end;

# The word of RECOG.Form_RootElementCode
RECOG.Form_RootElement := {R, kind, j, lambda} ->
    RECOG.Form_RootElementCode(R, kind, j, lambda)[1];

# The kinds of root elements on the pairs j >= 2, whose products
# RECOG.Form_Product shares, with their numbers
RECOG.Form_PairKinds := rec( See := 1, Sff := 2, M1j := 3, Mj1 := 4 );

# A product of root elements of <R>, a record of root elements of CL(n,q),
# as a word in R.Y, which shares the products of blocks of consecutive
# pairs with all products on R (see RECOG.GoingUpProduct); R keeps the
# trie. `apply(kind, j, lambda)` multiplies by the root element
# kind(j, lambda), the identity for lambda = 0, `mulPlain(y)` by the word
# y, and `word()` returns the product.
RECOG.Form_Product := function(R, n)
  local q, prod;

  q := Size(R.f);
  if not IsBound(R.trie) then
    R.trie := rec( next := rec() );
    R.block := RECOG.GoingUpBlockSize(n, q, 2);
    R.trieDegree := n;
  fi;
  n := R.trieDegree;
  prod := RECOG.GoingUpProduct(R.trie, R.one);
  return rec(
    apply := function(kind, j, lambda)
      local w;
      if IsZero(lambda) then
        return;
      fi;
      w := RECOG.Form_RootElementCode(R, kind, j, lambda);
      if R.block = 0 or not IsBound(RECOG.Form_PairKinds.(kind)) then
        prod.mulPlain(w[1]);
      else
        prod.mul(QuoInt(j - 2, R.block),
                 (RECOG.Form_PairKinds.(kind) * (n + 1) + j) * q + w[2], w[1]);
      fi;
    end,
    mulPlain := prod.mulPlain,
    word := prod.word );
end;

# The matrix of the root element <kind>(<j>, <lambda>) of <R> is the
# identity plus the entries c at the positions [i, k] of the triples
# [i, k, c] returned here.
RECOG.Form_RootElementEntries := function(R, kind, j, lambda)
  local c;

  c := R.conj(lambda);
  if kind = "Lf" then
    return [[1, 2, lambda]];
  elif kind = "Le" then
    return [[2, 1, R.eps * lambda]];
  elif kind = "See" then
    return [[2, 2 * j - 1, lambda], [2 * j, 1, -R.eps * c]];
  elif kind = "Sff" then
    return [[1, 2 * j, lambda], [2 * j - 1, 2, -R.eps * c]];
  elif kind = "M1j" then
    return [[1, 2 * j - 1, lambda], [2 * j, 2, -c]];
  fi;
  return [[2 * j - 1, 1, lambda], [2, 2 * j, -c]];
end;

# A record for a product b of root elements of <R>, built by elimination
# on the vector <y> of length n, for the list <opt>, empty or holding the
# transpose MT of an n x n matrix M: `y` is y b, `MT` is b^T opt[1], in
# place, or b^T if opt is empty, `apply(kind, j, lambda)` multiplies b by
# the root element kind(j, lambda), and `result()` returns a record with
# the components `word`, b as a word in R.Y built by RECOG.Form_Product,
# and, if opt is empty, `mat`, the matrix of b. Each entry of a root
# element costs O(n) field operations on MT.
RECOG.Form_Elimination := function(R, y, opt)
  local res, prod;

  res := rec( y := ShallowCopy(y) );
  prod := RECOG.Form_Product(R, Length(y));
  if Length(opt) = 0 then
    res.MT := MutableCopyMat(IdentityMat(Length(y), R.f));
    ConvertToMatrixRep(res.MT, R.f);
  else
    res.MT := opt[1];
  fi;
  res.apply := function(kind, j, lambda)
    local x;
    prod.apply(kind, j, lambda);
    # y r adds c y_i to y_k, and r^T M^T adds c times row i to row k
    for x in RECOG.Form_RootElementEntries(R, kind, j, lambda) do
      res.y[x[2]] := res.y[x[2]] + x[3] * res.y[x[1]];
      AddRowVector(res.MT[x[2]], res.MT[x[1]], x[3]);
    od;
  end;
  res.result := function()
    if Length(opt) = 0 then
      return rec( word := prod.word(), mat := TransposedMat(res.MT) );
    fi;
    return rec( word := prod.word() );
  end;
  return res;
end;
