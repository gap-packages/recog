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
##  The parts of the GoingUp for classical groups in their natural
##  representation (see SL/GoingUp.gi and the files of that name for
##  the other types) which the types share, and which the rewriting of
##  Rewrite.gi uses as well: words for root elements and their products,
##  the eliminations for the types with a form, and the isotropic Krylov
##  vectors of the cycles.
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

# <powers>[1]^<c> for an integer c > 0. powers[2] keeps the results for
# c <= RECOG.GoingUpPowerCacheBound in `cache`, and a new c which is the
# sum of two of these exponents costs one product. Otherwise the result
# is the product of the powers[1]^(2^k) for the binary digits of c, kept
# in `twos`, so that the SLP of a word with memory computes each square
# once; the partial products are cached as well.
RECOG.GoingUpPower := function(powers, c)
  local store, keep, bound, res, e, k, a, done;

  if not IsBound(powers[2]) then
    powers[2] := rec( twos := [powers[1]], cache := [powers[1]] );
  fi;
  store := powers[2];
  bound := RECOG.GoingUpPowerCacheBound;
  keep := c <= bound;
  if keep and IsBound(store.cache[c]) then
    return store.cache[c];
  fi;
  if keep then
    for a in [1 .. QuoInt(c, 2)] do
      if IsBound(store.cache[a]) and IsBound(store.cache[c - a]) then
        store.cache[c] := store.cache[a] * store.cache[c - a];
        return store.cache[c];
      fi;
    od;
  fi;

  res := fail;
  e := c;
  k := 1;
  done := 0;
  while e > 0 do
    if k > Length(store.twos) then
      if 2^(k - 1) <= bound and IsBound(store.cache[2^(k - 1)]) then
        store.twos[k] := store.cache[2^(k - 1)];
      else
        store.twos[k] := store.twos[k - 1]^2;
      fi;
      if 2^(k - 1) <= bound then
        store.cache[2^(k - 1)] := store.twos[k];
      fi;
    fi;
    if IsOddInt(e) then
      done := done + 2^(k - 1);
      if done <= bound and IsBound(store.cache[done]) then
        res := store.cache[done];
      elif res = fail then
        res := store.twos[k];
      else
        res := res * store.twos[k];
        if done <= bound then
          store.cache[done] := res;
        fi;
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

# A code of the nonzero <lambda> in the span of <basis> for the table
# <table> of RECOG.GoingUpRootTable, an integer in [1 .. q-1]:
# 1 + LogFFE(lambda, z) for z the primitive root of the field of the
# basis vectors, or, for fields larger than GAP's internal ones,
# c_1 + c_2 p + c_3 p^2 + ... for the coefficients c_k of lambda
RECOG.GoingUpRootCode := function(table, basis, lambda)
  local coeffs, p, code, k;

  if not IsBound(table.root) then
    table.root := PrimitiveRoot(DefaultField(BasisVectors(basis)));
  fi;
  if IsInternalRep(lambda) then
    return LogFFE(lambda, table.root) + 1;
  fi;
  coeffs := List(Coefficients(basis, lambda), IntFFE);
  p := Characteristic(lambda);
  code := 0;
  for k in [Length(coeffs), Length(coeffs) - 1 .. 1] do
    code := code * p + coeffs[k];
  od;
  return code;
end;

# The root element for <lambda> in GF(q), as the product of the
# words[k]^c_k for the coefficients c_k of lambda in <basis>, a basis of
# GF(q) or a subspace over GF(p), with the words of the table <table> of
# RECOG.GoingUpRootTable. Root elements in one root group are additive in
# lambda. A new lambda with several nonzero c_k is the root element for
# lambda without its last term, times words[k]^c_k, so it costs one
# product if that one was met before. <one> stands for lambda = 0.
# Returns the word and the code of RECOG.GoingUpRootCode, or 0 for
# lambda = 0.
RECOG.GoingUpRootWordCode := function(table, basis, lambda, one)
  local coeffs, code, y, last;

  if IsZero(lambda) then
    return [one, 0];
  fi;
  code := RECOG.GoingUpRootCode(table, basis, lambda);
  if not IsBound(table.words.(code)) then
    coeffs := List(Coefficients(basis, lambda), IntFFE);
    last := Last(PositionsProperty(coeffs, c -> c <> 0));
    y := RECOG.GoingUpPower(table.powers[last], coeffs[last]);
    if Number(coeffs, c -> c <> 0) > 1 then
      y := RECOG.GoingUpRootWordCode(table, basis,
               lambda - coeffs[last] * BasisVectors(basis)[last], one)[1] * y;
    fi;
    table.words.(code) := y;
  fi;
  return [table.words.(code), code];
end;

# The number b of consecutive slots per block of the `mul` of
# RECOG.GoingUpProduct in degree <n> over GF(<q>), with <k> parameters per
# slot: the q^(b k) products of a block must be few against the about n
# products on the same root elements. b = 0 turns the sharing off.
# Measured for q = 3, 9, 121 and n up to 1000.
RECOG.GoingUpBlockSize := {n, q, k} -> LogInt(n, q^k);

# The number b >= 1 of factors per block of the `shift` of
# RECOG.GoingUpProduct, for about <N> factors with <q> values each: N/b
# blocks cost one product each, as do the at most min(q^t, N/b) trie
# nodes of each depth t with 2 <= t <= b.
RECOG.GoingUpShiftBlockSize := function(N, q)
  local cost, b;
  cost := b -> QuoInt(N, b) + Sum([2 .. b], t -> Minimum(q^t, QuoInt(N, b)));
  b := 1;
  while cost(b + 1) < cost(b) do
    b := b + 1;
  od;
  return b;
end;

# The data which the products of RECOG.GoingUpProduct on one record of
# root elements share: <shift> is the element c whose powers conjugate the
# root elements of the first position to the others, or fail if there is
# only one position, and <block> the number of RECOG.GoingUpShiftBlockSize.
RECOG.GoingUpProductData := function(shift, block)
  local res;
  res := rec( block := block, trie := rec( next := rec() ),
              shiftTrie := rec( next := rec() ), shifted := rec(),
              single := [] );
  if shift <> fail then
    res.powers := [[shift], [shift^-1]];
    res.known := [[shift], [res.powers[2][1]]];
  fi;
  return res;
end;

# c^<e> for the shift c of the record <D> of RECOG.GoingUpProductData and
# an integer e <> 0: one product if c^(e-1) or c^(e+1) is known
RECOG.GoingUpShiftPower := function(D, e)
  local sign, known;
  sign := 1;
  if e < 0 then
    sign := 2;
    e := -e;
  fi;
  known := D.known[sign];
  if not IsBound(known[e]) then
    if IsBound(known[e - 1]) then
      known[e] := known[e - 1] * D.powers[sign][1];
    elif IsBound(known[e + 1]) then
      known[e] := known[e + 1] * D.powers[3 - sign][1];
    else
      known[e] := RECOG.GoingUpPower(D.powers[sign], e);
    fi;
  fi;
  return known[e];
end;

# A product of root words, built factor by factor, which shares the
# products of blocks of consecutive factors with all products built on
# the same record <D> of RECOG.GoingUpProductData, kept by the caller, as
# the four Russians method shares partial sums: the factors of a block
# follow a path of trie nodes, each holding the product so far, so a
# block met before costs one multiplication. The product starts with
# <one>.
# `shift(k, key, x)` multiplies by x^(c^k), for the shift c of D and a
# root element x of the first position with the integer key, unique for
# it on D. During a run of such factors, with k ascending in steps of at
# most D.block + 1, the product is kept as w c^k for the last k: then the
# next factor, at the position k + 1, multiplies w by c^-1 x, a word
# which does not depend on k, so the trie is shared by all positions; a
# position left out costs the factor c^-1. A factor on its own is the
# word c^-k x c^k, which D keeps.
# `mul(block, key, y)` multiplies by y in that block, for an integer key
# unique for y among the root elements on D: this shares the products of
# equal blocks only. `mulPlain(y)` multiplies by y outside any block, and
# `word()` returns the product. Factors identical to <one> are left out.
RECOG.GoingUpProduct := function(D, one)
  local word, node, block, len, pos, pending, inRun, times, flush, settle,
        symbol, framed, single, endRun;

  word := one;
  node := fail;
  # the block of `mul`, or fail in a block of `shift`
  block := fail;
  len := 0;
  # the product is word * node.word * c^pos, times pending, the first
  # factor [k, key, x] of a possible run
  pos := 0;
  pending := fail;
  inRun := false;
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
  settle := function()
    flush();
    if pos <> 0 then
      times(RECOG.GoingUpShiftPower(D, pos));
      pos := 0;
    fi;
    inRun := false;
  end;
  # the next factor y of a block of `shift`
  symbol := function(key, y)
    if node = fail or block <> fail then
      flush();
      node := D.shiftTrie;
      block := fail;
      len := 0;
    fi;
    if not IsBound(node.next.(key)) then
      if len = 0 then
        node.next.(key) := rec( word := y, next := rec() );
      else
        node.next.(key) := rec( word := node.word * y, next := rec() );
      fi;
    fi;
    node := node.next.(key);
    len := len + 1;
    if len >= D.block then
      flush();
    fi;
  end;
  # the factor x^(c^k) of a run
  framed := function(k, key, x)
    local step, ci, i;
    step := k - pos;
    if step < 0 or step > D.block + 1 then
      flush();
      times(RECOG.GoingUpShiftPower(D, -step));
      step := 0;
    fi;
    pos := k;
    inRun := true;
    if step = 0 then
      symbol(2 * key + 2, x);
      return;
    fi;
    ci := D.powers[2][1];
    for i in [2 .. step] do
      symbol(0, ci);
    od;
    if not IsBound(D.shifted.(key)) then
      D.shifted.(key) := ci * x;
    fi;
    symbol(2 * key + 1, D.shifted.(key));
  end;
  # the factor x^(c^k) on its own
  single := function(k, key, x)
    settle();
    if k > 0 then
      if not IsBound(D.single[k]) then
        D.single[k] := rec();
      fi;
      if not IsBound(D.single[k].(key)) then
        D.single[k].(key) := RECOG.GoingUpShiftPower(D, -k) * x
                             * RECOG.GoingUpShiftPower(D, k);
      fi;
      x := D.single[k].(key);
    fi;
    times(x);
  end;
  endRun := function()
    if pending <> fail then
      single(pending[1], pending[2], pending[3]);
      pending := fail;
    fi;
  end;
  return rec(
    shift := function(k, key, x)
      local step;
      if pending <> fail then
        step := k - pending[1];
        if step < 0 or step > D.block + 1 then
          endRun();
        else
          framed(pending[1], pending[2], pending[3]);
          pending := fail;
        fi;
      fi;
      if inRun and k >= pos and k <= pos + D.block + 1 then
        framed(k, key, x);
      else
        pending := [k, key, x];
      fi;
    end,
    mul := function(blk, key, y)
      endRun();
      if node = fail or blk <> block then
        settle();
        node := D.trie;
        block := blk;
      fi;
      if not IsBound(node.next.(key)) then
        if IsIdenticalObj(node, D.trie) then
          node.next.(key) := rec( word := y, next := rec() );
        else
          node.next.(key) := rec( word := node.word * y, next := rec() );
        fi;
      fi;
      node := node.next.(key);
    end,
    mulPlain := function(y)
      endRun();
      settle();
      times(y);
    end,
    word := function()
      endRun();
      settle();
      return word;
    end );
end;

#############################################################################
##
##  Root elements and eliminations for the types with a form, Sp, SU and
##  orthogonal groups (see Omega/GoingUp.gi).
##
##  Vectors are rows of coordinates relative to a standard basis
##  (e_1, f_1, ..., e_m, f_m), so e_i and f_i have the indices 2i-1 and 2i.
##  beta is the form of RECOG.ClassicalForm, beta(x, y) = x J y^sigma, with
##  sigma the identity for Sp and the involution c -> c^q0 of GF(q0^2) for
##  SU, and eps = beta(f_i, e_i) is -1 for Sp and 1 for SU. For isotropic
##  w, T(w, lambda) denotes the transvection
##  x -> x + lambda * beta(x, w) * w, an isometry if
##  lambda^sigma = -eps * lambda, that is, for SU if lambda has trace 0.
##
##  [EHNPR] (see GoingDown.gi) obtains words in standard generators Y for
##  elements of CL(n,q), such as the conjugators and transvections in
##  'Constructing the enlarged group', by constructive membership testing
##  (Costi, PhD thesis, Queen Mary, University of London, 2009). Here they
##  are products of the root elements of RECOG.Sp_RootElements resp.
##  RECOG.SU_RootElements and of a torus element, found by elimination,
##  which yields each word together with its matrix.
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
##   - `shift`: an element fixing e_1, f_1 and mapping e_j to e_(j+1) and
##     f_j to f_(j+1) for 2 <= j < m, or fail for m < 3, `conjugator`:
##     conjugator[j] is shift^(j-2), and `powers`: a cache for
##     RECOG.Form_RootElement
##   - `product`, `block`, `productDegree`: the shared products of
##     RECOG.Form_Product, made by its first call
##   - `aniso` (only orthogonal groups of type - or o, see Rewrite.gi, and
##     SU of odd degree, see SU/Rewrite.gi): a record with components
##     `pos`, the indices of the basis w_1 (and w_2) of the anisotropic
##     part, which follows the m hyperbolic pairs, `pairs`, the number m,
##     `gram`, the Gram matrix on <w_1, w_2> resp. <w_1>, `unit`, the
##     parameter of w_1, `toField`, a function mapping a vector z of the
##     anisotropic part to the parameter of Fw(z) and Ew(z) in bases.Fw and
##     bases.Ew, for q even `quad`, the matrix of Q on <w_1, w_2> (see
##     RECOG.ClassicalForm), and for SU `lambda`, see below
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
##     f_1 -> f_1 - lambda^sigma f_j;
##   - with `aniso`, for z in the anisotropic part, the Siegel
##     transformations Fw(z) = rho(f_1, z): e_1 -> e_1 - z - Q(z) f_1,
##     w_i -> w_i + beta(w_i, z) f_1, and Ew(z) = rho(e_1, z): f_1 -> f_1 -
##     z - Q(z) e_1, w_i -> w_i + beta(w_i, z) e_1; for SU, -Q(z) is
##     lambda(kind, z) with kind = "Fw" resp. "Ew".
##
#############################################################################

# The table of RECOG.GoingUpRootTable for the root elements <kind>(<j>, .)
# of <R>, kept as R.powers.(kind)[j]: the conjugates of R.(kind) by
# R.conjugator[j]
RECOG.Form_RootTable := function(R, kind, j)
  local powers;

  powers := R.powers.(kind);
  if not IsBound(powers[j]) then
    if j = 2 then
      powers[j] := RECOG.GoingUpRootTable(R.(kind));
    else
      powers[j] := RECOG.GoingUpRootTable(
                       List(R.(kind), y -> y^R.conjugator[j]));
    fi;
  fi;
  return powers[j];
end;

# The root element <kind>(<j>, <lambda>) of <R>, as a word in R.Y, where
# <kind> is one of "Lf", "Le", "See", "Sff", "M1j", "Mj1", "Fw", "Ew",
# and <j> is ignored for "Lf", "Le", "Fw" and "Ew", whose table is that
# for j = 2. Returns the word and the code of RECOG.GoingUpRootWordCode.
RECOG.Form_RootElementCode := function(R, kind, j, lambda)
  if kind in ["Fw", "Ew"] then
    lambda := R.aniso.toField(lambda);
  fi;
  if kind in ["Lf", "Le", "Fw", "Ew"] then
    j := 2;
  fi;
  return RECOG.GoingUpRootWordCode(RECOG.Form_RootTable(R, kind, j),
                                   R.bases.(kind), lambda, R.one);
end;

# The word of RECOG.Form_RootElementCode
RECOG.Form_RootElement := {R, kind, j, lambda} ->
    RECOG.Form_RootElementCode(R, kind, j, lambda)[1];

# The kinds of root elements on the pairs j >= 2, whose products
# RECOG.Form_Product shares, with their numbers
RECOG.Form_PairKinds := rec( See := 1, Sff := 2, M1j := 3, Mj1 := 4 );

# The least degree n in which RECOG.Form_Product uses the `shift` of
# RECOG.GoingUpProduct: with fewer than three pairs j >= 2 the runs are
# too short for it
RECOG.Form_ShiftMinDegree := 8;

# A product of root elements of <R>, a record of root elements of CL(n,q),
# as a word in R.Y, which shares the products of consecutive root
# elements on the pairs j >= 2 with all products on R (see
# RECOG.GoingUpProduct): for n >= RECOG.Form_ShiftMinDegree whatever the
# pairs, else those of blocks of consecutive pairs. R keeps the data as
# `product`, `block` and `productDegree`. `apply(kind, j, lambda)`
# multiplies by the root element kind(j, lambda), the identity for
# lambda = 0, `mulPlain(y)` by the word y, and `word()` returns the
# product.
RECOG.Form_Product := function(R, n)
  local q, prod;

  q := Size(R.f);
  if not IsBound(R.product) then
    # an element of CL(n,q) has about n^2 / 2 root elements, of two pairs
    # of kinds
    R.product := RECOG.GoingUpProductData(R.shift,
                     RECOG.GoingUpShiftBlockSize(QuoInt(n^2, 4), q));
    R.block := RECOG.GoingUpBlockSize(n, q, 2);
    R.productDegree := n;
  fi;
  n := R.productDegree;
  prod := RECOG.GoingUpProduct(R.product, R.one);
  return rec(
    apply := function(kind, j, lambda)
      local w;
      if IsZero(lambda) then
        return;
      fi;
      if not IsBound(RECOG.Form_PairKinds.(kind)) then
        prod.mulPlain(RECOG.Form_RootElement(R, kind, j, lambda));
      elif n >= RECOG.Form_ShiftMinDegree then
        # kind(j, lambda) = kind(2, lambda)^(shift^(j - 2))
        w := RECOG.Form_RootElementCode(R, kind, 2, lambda);
        prod.shift(j - 2, RECOG.Form_PairKinds.(kind) * q + w[2], w[1]);
      elif R.block = 0 then
        prod.mulPlain(RECOG.Form_RootElement(R, kind, j, lambda));
      else
        w := RECOG.Form_RootElementCode(R, kind, j, lambda);
        prod.mul(QuoInt(j - 2, R.block),
                 (RECOG.Form_PairKinds.(kind) * (n + 1) + j) * q + w[2], w[1]);
      fi;
    end,
    mulPlain := prod.mulPlain,
    word := prod.word );
end;

# The matrix of the root element <kind>(<j>, <lambda>) of <R> is the
# identity plus the entries c at the positions [i, k] of the triples
# [i, k, c] returned here. For "Fw" and "Ew" some k is also an i; the
# entries which read row i come before those which change it, so applying
# them in order acts as the matrix. These map the partner of a = f_1 resp.
# e_1 to it minus z plus lam a, with lam = -Q(z), or for SU of odd degree
# lam = R.aniso.lambda(kind, z) (see SU/Rewrite.gi).
RECOG.Form_RootElementEntries := function(R, kind, j, lambda)
  local c, a, pos, bz, res, i;

  if kind in ["Fw", "Ew"] then
    # rho(a, z) for a = f_1 resp. e_1, whose partner has the index 3 - a
    a := 2;
    if kind = "Ew" then
      a := 1;
    fi;
    pos := R.aniso.pos;
    # beta(w_i, z)
    bz := List(lambda * R.aniso.gram, R.conj);
    res := [];
    for i in [1 .. Length(pos)] do
      if not IsZero(bz[i]) then
        Add(res, [pos[i], a, bz[i]]);
      fi;
    od;
    for i in [1 .. Length(pos)] do
      if not IsZero(lambda[i]) then
        Add(res, [3 - a, pos[i], -lambda[i]]);
      fi;
    od;
    if IsBound(R.aniso.lambda) then
      c := -R.aniso.lambda(kind, lambda);
    elif IsBound(R.aniso.quad) then
      c := lambda * R.aniso.quad * lambda;
    else
      c := (bz * lambda) / 2;
    fi;
    Add(res, [3 - a, a, -c]);
    return res;
  fi;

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

# A record for a product b of root elements and powers of the torus
# element of <R>, built by elimination on the vector <y> of length n, for
# the list <opt> of optional arguments of RECOG.Form_MapToStd: `y` is y b,
# `MT` is b^T opt[1], in place, or b^T if opt is empty,
# `apply(kind, j, lambda)` multiplies b by the root element
# kind(j, lambda), `scale(k)` by R.torus^k, and `result()` returns the
# record of RECOG.Form_MapToStd, with b as a word in R.Y built by
# RECOG.Form_Product. Each entry of a root element costs O(n) field
# operations on MT.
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
  res.scale := function(k)
    local i, c;
    prod.mulPlain(R.torus^k);
    for i in [1 .. Length(R.torusDiag)] do
      c := R.torusDiag[i]^k;
      res.y[i] := c * res.y[i];
      res.MT[i] := c * res.MT[i];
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

# An element b of CL(n,q) which maps the nonzero vector <y> to
# e_1 + (nu/2) f_1, nu = beta(y, y), that is, to e_1 if y is isotropic, and
# to e_1 + Q(y) f_1 for orthogonal groups. It
# clears the coordinates of y one by one with root elements, as in
# Gaussian elimination, and scales the e_1-coordinate to 1 by the torus.
# Returns a record with the following components:
#  - `word`: b, as a word in R.Y
#  - `mat`: the matrix of b
# With the optional argument MT, the transpose of an n x n matrix M, `mat`
# is left out and MT is replaced by (M b)^T in place, in O(n^2) instead of
# O(n^3) field operations.
RECOG.Form_MapToStd := function(R, y, MT...)
  local n, m, elim, apply, j, z, nu;

  n := Length(y);
  m := n / 2;
  if IsBound(R.aniso) then
    m := R.aniso.pairs;
  fi;
  elim := RECOG.Form_Elimination(R, y, MT);
  apply := elim.apply;
  y := elim.y;

  # make the e_1-coordinate nonzero; without Le (orthogonal groups), for
  # y = c f_1 first f_1 -> f_1 + e_2, or, with an anisotropic part,
  # f_1 -> f_1 - w_1 - Q(w_1) e_1, which leaves the pairs alone
  if IsZero(y[1]) then
    if not IsZero(y[2]) and IsBound(R.Le) then
      apply("Le", 1, R.longUnit);
    else
      j := PositionNonZero(y, 2);
      if j > 2 * m and IsBound(R.aniso) then
        apply("Ew", 1, R.aniso.unit);
      else
        if j > 2 * m then
          apply("See", 2, One(R.f));
          j := 3;
        fi;
        if IsOddInt(j) then
          apply("Mj1", (j + 1) / 2, One(R.f));
        else
          apply("See", j / 2, One(R.f));
        fi;
      fi;
    fi;
  fi;

  # clear the other pairs and the anisotropic part, then make the
  # e_1-coordinate 1
  for j in [2 .. m] do
    if not IsZero(y[2 * j - 1]) then
      apply("M1j", j, -y[2 * j - 1] / y[1]);
    fi;
    if not IsZero(y[2 * j]) then
      apply("Sff", j, -y[2 * j] / y[1]);
    fi;
  od;
  if IsBound(R.aniso) then
    z := y{R.aniso.pos};
    if not IsZero(z) then
      apply("Fw", 1, z / y[1]);
    fi;
  fi;
  if not IsOne(y[1]) then
    elim.scale(LogFFE(y[1]^-1, R.gamma));
  fi;

  # y = e_1 + c f_1 has the norm nu = c^sigma + eps c, and nu/2 - c is a
  # parameter of Lf; nu = 0 for Sp; orthogonal groups have no Lf, and
  # c = Q(y). For SU in characteristic 2, nu h replaces nu/2, with
  # h = R.half of trace 1.
  if IsBound(R.Lf) then
    nu := R.conj(y[2]) + R.eps * y[2];
    if IsBound(R.half) then
      nu := nu * R.half;
    elif not IsZero(nu) then
      nu := nu / 2;
    fi;
    if y[2] <> nu then
      apply("Lf", 1, nu - y[2]);
    fi;
  fi;

  Assert(1, IsOne(y[1]) and IsZero(y{[3 .. n]}));
  return elim.result();
end;

# An element b of CL(n,q) which fixes e_1 and maps the isotropic vector
# <y> to f_1, where beta(e_1, y) = 1, as a record like that of
# RECOG.Form_MapToStd, with the same optional argument
RECOG.Form_MapToF1FixingE1 := function(R, y, MT...)
  local n, m, elim, apply, j, z;

  n := Length(y);
  m := n / 2;
  if IsBound(R.aniso) then
    m := R.aniso.pairs;
  fi;
  if not IsOne(y[2]) then
    ErrorNoReturn("RECOG.Form_MapToF1FixingE1: beta(e_1, <y>) must be 1");
  fi;
  elim := RECOG.Form_Elimination(R, y, MT);
  apply := elim.apply;
  y := elim.y;

  # these root elements fix e_1 and add multiples of the f_1-coordinate;
  # the last one clears the e_1-coordinate, as y is isotropic
  for j in [2 .. m] do
    if not IsZero(y[2 * j - 1]) then
      apply("See", j, -y[2 * j - 1]);
    fi;
    if not IsZero(y[2 * j]) then
      apply("Mj1", j, R.conj(y[2 * j]));
    fi;
  od;
  if IsBound(R.aniso) then
    z := y{R.aniso.pos};
    if not IsZero(z) then
      apply("Ew", 1, z);
    fi;
  fi;
  if not IsZero(y[1]) then
    apply("Le", 1, -R.eps * y[1]);
  fi;

  Assert(1, y = IdentityMat(n, R.f)[2]);
  return elim.result();
end;

# u(x^-1) modulo <g>, for polynomials <u> and <g> in the polynomial ring
# <R>, g(0) <> 0: x^D u(x^-1) is u with its coefficients reversed, for
# D = deg u
RECOG.Form_ReciprocalMod := function(R, u, g)
  local x, c, ind;

  x := IndeterminatesOfPolynomialRing(R)[1];
  c := CoefficientsOfUnivariatePolynomial(u mod g);
  if c = [] then
    return Zero(R);
  fi;
  ind := IndeterminateNumberOfUnivariateRationalFunction(x);
  return (UnivariatePolynomial(CoefficientsRing(R), Reversed(c), ind)
          * PowerMod(R, QuotientMod(R, One(R), x, g), Length(c) - 1, g))
         mod g;
end;

# A z with z z^dagger = <a> in the field K = F[x]/(<f>), or fail, for
# f = f^dagger irreducible in the polynomial ring <R> over F,
# a^dagger = a^sigma(x^-1) with sigma: c -> c^<q0> on F (the identity for
# q0 = |F|), and a in the fixed field L of dagger. For f = x - 1 or x + 1
# and sigma the identity, dagger is the identity of K = F, and z is a
# square root of a. Otherwise dagger is the Frobenius map z -> z^Q of K
# over L, |K| = Q^2, and the norm z -> z^(Q+1) maps K^* onto L^*:
# - for q even, z = a^(Q/2) lies in L and has the norm z^2 = a;
# - for q odd, z = w s for a random w such that b = a / N(w) is a square
#   of L, and s in L with s^2 = b, by Tonelli-Shanks with the help of a
#   non-square N(v) of L.
RECOG.Form_NormPreimage := function(R, f, a, q0)
  local F, q, k, one, z, Q, ind, random, norm, isSquare, w, b, c, T, S, t,
        s, i, u, y;

  F := CoefficientsRing(R);
  q := Size(F);
  k := DegreeOfLaurentPolynomial(f);
  one := One(R);
  if IsZero(a) then
    return a;
  elif k = 1 and q0 = q then
    z := RootFFE(F, Value(a, Zero(F)), 2);
    if z = fail then
      return fail;
    fi;
    return z * one;
  fi;

  Q := RootInt(q^k);
  if IsEvenInt(q) then
    return PowerMod(R, a, Q / 2, f);
  fi;

  ind := IndeterminateNumberOfUnivariateRationalFunction(f);
  random := {} -> UnivariatePolynomial(F, List([1 .. k], i -> Random(F)),
                                       ind);
  norm := u -> PowerMod(R, u, Q + 1, f);
  isSquare := u -> PowerMod(R, u, (Q - 1) / 2, f) = one;
  repeat
    w := random();
    b := norm(w);
  until not IsZero(b) and isSquare(QuotientMod(R, a, b, f));
  b := QuotientMod(R, a, b, f);
  repeat
    c := norm(random());
  until not IsZero(c) and not isSquare(c);

  # Q - 1 = 2^S T, T odd: z = c^T generates the Sylow 2-subgroup of L^*,
  # and s = b^((T+1)/2) has s^2 = b t for t = b^T in that subgroup; each
  # step makes the order of t smaller and keeps s^2 = b t
  T := Q - 1;
  S := 0;
  while IsEvenInt(T) do
    T := T / 2;
    S := S + 1;
  od;
  z := PowerMod(R, c, T, f);
  t := PowerMod(R, b, T, f);
  s := PowerMod(R, b, (T + 1) / 2, f);
  while t <> one do
    # t has order 2^i
    i := 0;
    u := t;
    repeat
      u := u^2 mod f;
      i := i + 1;
    until u = one;
    y := PowerMod(R, z, 2^(S - i - 1), f);
    S := i;
    z := y^2 mod f;
    t := (t * z) mod f;
    s := (s * y) mod f;
  od;
  return (w * s) mod f;
end;

# For q even: a z with z z^dagger = <a> modulo f^<e>, a^dagger = a(x^-1),
# for f = f^dagger irreducible in the polynomial ring <R> over GF(q),
# other than x + 1, and a self-adjoint; or fail if f divides a. z starts
# as the square root of a modulo f. For n = z z^dagger and r = n + a, the
# step z -> z (1 + x eta), eta = r / (n t) with the unit t = x + x^-1,
# makes the new r equal to n eta^2, as
# (1 + x eta)(1 + x^-1 eta) = 1 + t eta + eta^2: the power of f dividing
# r at least doubles.
RECOG.Form_Char2NormLift := function(R, f, e, a)
  local x, g, t, z, n, r;

  if IsZero(a mod f) then
    return fail;
  fi;
  x := IndeterminatesOfPolynomialRing(R)[1];
  g := f^e;
  t := (x + QuotientMod(R, One(R), x, g)) mod g;
  z := RECOG.Form_NormPreimage(R, f, a mod f, Size(CoefficientsRing(R)));
  repeat
    n := (z * RECOG.Form_ReciprocalMod(R, z, g)) mod g;
    r := (n + a) mod g;
    if IsZero(r) then
      return z;
    fi;
    z := (z * (One(R) + x * QuotientMod(R, r, n * t, g))) mod g;
  until false;
end;

# For q even: a z with z z^dagger = <a> modulo (x + 1)^(2k),
# a^dagger = a(x^-1), for x in the polynomial ring <R> over GF(q) and a
# self-adjoint; or fail. With t = x + x^-1 = (x + 1)^2 / x, the ring is
# B + B x for B = F[t], t^k = 0, and x^-1 = x + t, so z = u + v x has
# z z^dagger = u^2 + t u v + v^2 in B; a must lie in B. For
# u = sum_i u_i t^i and v = sum_i v_i t^i, the coefficient of t^l is
# (u_(l/2) + v_(l/2))^2 for even l plus the sum of the u_i v_j with
# i + j = l - 1. So l = 0 and l = 1 give u_0 + v_0 = s, the square root of
# a_0, and u_0 v_0 = a_1, a quadratic equation; l = 2 holds for
# u_1 = v_1 = a_2 / s; and for l > 2, the terms u_0 v_(l-1) + u_(l-1) v_0
# with one of u_(l-1), v_(l-1) zero fix the other.
RECOG.Form_Char2NormRootAtOne := function(R, a, k)
  local F, x, g, t, coeffs, tp, i, alpha, u, v, s, w, l, rhs, z;

  F := CoefficientsRing(R);
  x := IndeterminatesOfPolynomialRing(R)[1];
  g := (x + 1)^(2 * k);
  t := (x + QuotientMod(R, One(R), x, g)) mod g;

  # the coordinates alpha of a in the basis t^i, t^i x, 0 <= i < k
  coeffs := function(y)
    y := ShallowCopy(CoefficientsOfUnivariatePolynomial(y mod g));
    Append(y, ListWithIdenticalEntries(2 * k - Length(y), Zero(F)));
    return y;
  end;
  tp := [One(R)];
  for i in [2 .. k] do
    tp[i] := (tp[i - 1] * t) mod g;
  od;
  alpha := SolutionMat(List(Concatenation(tp, List(tp, y -> (y * x) mod g)),
                            coeffs),
                       coeffs(a));
  if not IsZero(alpha{[k + 1 .. 2 * k]}) then
    return fail;
  fi;

  # u[i + 1] = u_i, v[i + 1] = v_i
  u := ListWithIdenticalEntries(k, Zero(F));
  v := ShallowCopy(u);
  s := RECOG.SqrtFFE2(alpha[1], Size(F));
  if k = 1 then
    u[1] := s;
  elif IsZero(s) then
    return fail;
  else
    # u_0 = w s with w^2 + w = a_1 / s^2
    w := RootsOfUPol(F, UnivariatePolynomial(F, [alpha[2] / s^2, One(F),
                                                 One(F)]));
    if w = [] then
      return fail;
    fi;
    u[1] := w[1] * s;
    v[1] := s + u[1];
    if k > 2 then
      u[2] := alpha[3] / s;
      v[2] := u[2];
    fi;
    for l in [3 .. k - 1] do
      rhs := alpha[l + 1] + Sum([1 .. l - 2], i -> u[i + 1] * v[l - i]);
      if IsEvenInt(l) then
        rhs := rhs + (u[l / 2 + 1] + v[l / 2 + 1])^2;
      fi;
      if IsZero(u[1]) then
        u[l] := rhs / v[1];
      else
        v[l] := rhs / u[1];
      fi;
    od;
  fi;
  z := Sum([1 .. k], i -> ((u[i] + v[i] * x) * tp[i]) mod g);
  Assert(1, (z * RECOG.Form_ReciprocalMod(R, z, g)) mod g = a mod g);
  return z;
end;

# A polynomial p with p p^dagger = c <N> modulo <chi>, or fail, for
# a^dagger = a^sigma(x^-1) with sigma: c -> c^<q0> on <F> (the identity
# for q0 = |F|), chi = chi^dagger monic, N = N^dagger, and c = 1 or a
# non-square of F. By the Chinese remainder theorem, p is found modulo
# each power f^e of an irreducible factor f of chi:
# - for f <> f^dagger, the monic multiple of x^deg(f) f^sigma(1/x),
#   p = N modulo f^e and p = 1 modulo (f^dagger)^e;
# - for f = f^dagger and e = 1, by RECOG.Form_NormPreimage. If q is odd
#   and sigma the identity, that is a square root modulo x - 1 and x + 1,
#   and c makes the nonzero values of N at 1 and -1 squares, if possible;
# - e > 1 occurs only for q even and sigma the identity:
#   by RECOG.Form_Char2NormRootAtOne for f = x + 1 and by
#   RECOG.Form_Char2NormLift otherwise.
RECOG.Form_NormRoot := function(F, chi, N, q0)
  local q, one, ind, R, x, ends, squares, mods, rems, done, facs, fe, f, e,
        co, fs, a, z, p, M, i;

  q := Size(F);
  one := One(F);
  ind := IndeterminateNumberOfUnivariateRationalFunction(chi);
  R := PolynomialRing(F, [ind]);
  x := IndeterminatesOfPolynomialRing(R)[1];

  if IsOddInt(q) and q0 = q then
    ends := Filtered([one, -one], eps -> IsZero(Value(chi, eps)));
    squares := Set(Filtered(List(ends, eps -> Value(N, eps)),
                            y -> not IsZero(y)),
                   y -> y^((q - 1) / 2));
    if Length(squares) > 1 then
      return fail;
    elif squares = [-one] then
      N := PrimitiveRoot(F) * N;
    fi;
  fi;

  mods := [];
  rems := [];
  done := [];
  if IsOddInt(q) then
    # chi is squarefree
    facs := List(RECOG.PolFactorsSquarefree(F, chi), f -> [f, 1]);
  else
    facs := Collected(Factors(R, chi));
  fi;
  for fe in facs do
    f := fe[1];
    e := fe[2];
    if f in done then
      continue;
    fi;
    co := List(CoefficientsOfUnivariatePolynomial(f), y -> y^q0);
    fs := UnivariatePolynomial(F, Reversed(co) / co[1], ind);
    a := N mod f^e;
    if fs <> f then
      Add(done, fs);
      Append(mods, [f^e, fs^e]);
      Append(rems, [a, One(R)]);
      continue;
    elif e = 1 then
      z := RECOG.Form_NormPreimage(R, f, a, q0);
    elif f = x + 1 then
      z := RECOG.Form_Char2NormRootAtOne(R, a, e / 2);
    else
      z := RECOG.Form_Char2NormLift(R, f, e, a);
    fi;
    if z = fail then
      return fail;
    fi;
    Add(mods, f^e);
    Add(rems, z);
  od;

  # p = rems[i] modulo mods[i], and M the product of the mods[j], j <= i
  p := Zero(R);
  M := One(R);
  for i in [1 .. Length(mods)] do
    p := p + M * QuotientMod(R, rems[i] - p, M, mods[i]);
    M := M * mods[i];
  od;
  return p mod chi;
end;

# The coefficients of a polynomial p, lowest degree first, such that
# e = c p(h) has beta(e, e h^j) = 0 for 0 <= j < k and beta(e, e h^k) <> 0,
# or fail. Here h is an isometry of the form beta(x, y) = x J y^(sigma T)
# of type <type>, "Sp", "SU", "O+" or "O", on W = GF(q)^n, n = 2m
# (n = 2m + 1 for "O"; also n = 2m + 1 for "SU"), over <F> (sigma the
# identity, resp. c -> c^q0 for F = GF(q0^2)), with characteristic
# polynomial <chi>, squarefree except as below; c is a cyclic vector of
# h, <phi> the list of the beta(c, c h^i), 0 <= i <= n, which gives n,
# and k = m, resp. k = m - 1 for "O+". Then e, e h, ..., e h^(k-1) span a
# totally isotropic (singular) space, and for SU of even degree, where
# det h = 1, beta(e, e h^m) has trace 0.
# With phi(a) = beta(c, c a(h)), beta(e, e h^j) = phi(N x^j) for
# N = p p^dagger, a^dagger = a^sigma(x^-1), in A = F[x]/chi. The
# conditions on the self-adjoint N are linear over the fixed field of
# sigma, with a one-dimensional solution space <N0> in general, and
# RECOG.Form_NormRoot solves the norm equation p p^dagger = N0, up to a
# scalar of the fixed field, in the factors of A.
# In characteristic 2, chi may have repeated factors, also x + 1, for
# "Sp"; for "O+", chi must not have the root 1, and the optional argument
# is Q(c). There N = nu_0 + sum_(k>0) nu_k (x^k + x^-k): the conditions for
# j > 0 are those above without the term phi(x^0) for nu_0, and for O+,
# Q(e) = nu_0 Q(c) + sum_(k>0) nu_k phi(x^k) replaces phi(N) = 0.
RECOG.Form_IsotropicKrylovPolynomial := function(phi, F, chi, type, Qc...)
  local n, m, q, q0, even, ph, omega, F0, coords, M, k, nu, cands, top, R,
        x, xinv, a, N, p;

  n := Length(phi) - 1;
  m := n / 2;
  if type = "O" then
    # as "O+" with one more unknown and condition
    m := (n + 1) / 2;
    type := "O+";
  elif type = "SU" and IsOddInt(n) then
    # the solution space has dimension 2 in general
    m := (n - 1) / 2;
  fi;
  q := Size(F);
  even := type in ["O+", "Sp"] and IsEvenInt(q);
  q0 := q;
  if type = "SU" then
    q0 := RootInt(q);
  fi;

  # phi(x^i), where phi(x^-i) = beta(c h^i, c) is -phi(x^i),
  # phi(x^i)^sigma resp. phi(x^i)
  ph := function(i)
    if i >= 0 then
      return phi[i + 1];
    elif type = "SU" then
      return phi[1 - i]^q0;
    elif type = "O+" then
      return phi[1 - i];
    fi;
    return -phi[1 - i];
  end;

  # N = sum_k (nu_k x^k + nu_k^sigma x^-k), 0 <= k <= m, with
  # phi(N x^j) = 0 for 0 <= j < m, as GF(q0)-linear equations in the
  # coordinates of the nu_k in the basis 1, omega of F over GF(q0); for Sp
  # omega = 0, nu_m = 0, and phi(N) = 0 holds already. Row k of the system
  # is the list of the phi(x^(k+j)) + phi(x^(j-k)), j = 0, 1, ...
  if type = "SU" then
    # z = a + b omega with b = (z - z^sigma) / (omega - omega^sigma)
    omega := PrimitiveRoot(F);
    F0 := (omega - omega^q0)^-1;
    coords := function(z)
      local b;
      b := (z - z^q0) * F0;
      return [z - b * omega, b];
    end;
    M := [];
    for k in [0 .. m] do
      for nu in [One(F), omega] do
        Add(M, Concatenation(List([0 .. m - 1],
                    j -> coords(nu^q0 * ph(k + j) + nu * ph(j - k)))));
      od;
    od;
    cands := List(NullspaceMat(M), v -> List([0 .. m],
                  k -> v[2 * k + 1] * One(F) + v[2 * k + 2] * omega));
    if IsOddInt(n) then
      cands := Concatenation(cands, List(Combinations(cands, 2), Sum));
    fi;
  elif type = "O+" then
    # phi(N x^j) = 0 for 0 <= j < m - 1; the value at m - 1 is tested below
    M := List([0 .. m - 1], k -> List([0 .. m - 2],
                                      j -> ph(k + j) + ph(j - k)));
    if even then
      M[1] := List([0 .. m - 2], ph);
      M[1][1] := Qc[1];
      for k in [1 .. m - 1] do
        M[k + 1][1] := ph(k);
      od;
    fi;
    cands := NullspaceMat(M);
    if Length(cands) <> 1 then
      return fail;
    fi;
    cands := [Concatenation(cands[1], [Zero(F)])];
  else
    M := List([0 .. m - 1], k -> List([1 .. m - 1],
                                      j -> ph(k + j) + ph(j - k)));
    if even then
      M[1] := List([1 .. m - 1], ph);
    fi;
    cands := NullspaceMat(M);
    if Length(cands) <> 1 then
      return fail;
    fi;
    cands := [Concatenation(cands[1], [Zero(F)])];
  fi;

  # a nu with N <> 0 and phi(N x^top) <> 0, top = m resp. m - 1 for "O+",
  # and p with p p^dagger = N
  top := m;
  if type = "O+" then
    top := m - 1;
  fi;
  R := PolynomialRing(F,
                      [IndeterminateNumberOfUnivariateRationalFunction(chi)]);
  x := IndeterminatesOfPolynomialRing(R)[1];
  xinv := QuotientMod(R, One(R), x, chi);
  for nu in cands do
    if even then
      a := nu[1] * ph(top) + Sum([1 .. m], k -> nu[k + 1] * (ph(k + top)
                                                             + ph(top - k)));
    else
      a := Sum([0 .. m], k -> nu[k + 1]^q0 * ph(k + top)
                              + nu[k + 1] * ph(top - k));
    fi;
    if IsZero(a) then
      continue;
    fi;

    # N = x^-m sum_k (nu_k x^(m+k) + nu_k^sigma x^(m-k)), with the term
    # nu_0 once for q even
    N := Sum([0 .. m], k -> nu[k + 1] * x^(m + k) + nu[k + 1]^q0 * x^(m - k));
    if even then
      N := N + nu[1] * x^m;
    fi;
    N := (N * PowerMod(R, xinv, m, chi)) mod chi;
    # for odd n, the solution space gives no unit by itself
    if IsZero(N) or (IsOddInt(n) and type = "SU"
                     and DegreeOfLaurentPolynomial(Gcd(R, N, chi)) > 0) then
      continue;
    fi;
    p := RECOG.Form_NormRoot(F, chi, N, q0);
    if p = fail then
      return fail;
    fi;
    return CoefficientsOfUnivariatePolynomial(p);
  od;
  return fail;
end;
