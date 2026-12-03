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

# A preimage z of <a> under the norm N: z -> z^(q0^k + 1) of the field
# K = F[x]/(<f>) of order q0^(2k) onto its subfield L of order q0^k, for
# F = GF(q0^2) with q0 odd, a <> 0 in L, and <f> irreducible of degree k,
# which is odd, with f^dagger = f; <f> and <a> are polynomials in the sense
# of RECOG.Pol.
# With q0^k - 1 = 2^S Q, Q odd: r = a^((Q+1)/2) has r^2 = a t, and t = a^Q
# lies in the Sylow 2-subgroup of L^*, which is generated by an element c
# of GF(q0), as k is odd. So t = c^j, and z = r c^(-j/2) for even j. For
# odd j, a is a non-square: then z = r c^((1-j)/2) / theta for theta in F
# with theta^(q0+1) = c, which is N(theta).
RECOG.Form_NormPreimage := function(F, f, a)
  local q0, k, Q, S, u, r, t, theta, c, j, i;

  q0 := RootInt(Size(F));
  k := Length(f) - 1;
  Q := q0^k - 1;
  S := 0;
  while IsEvenInt(Q) do
    Q := Q / 2;
    S := S + 1;
  od;
  if Q < Size(F)^2 then
    u := RECOG.PolPowerMod(a, (Q - 1) / 2, f);
  else
    u := RECOG.PolPowerModFrobenius(F, a, (Q - 1) / 2, f,
                                    RECOG.PolFrobeniusMatrix(F, f));
  fi;
  r := RECOG.PolProductMod(u, a, f);
  t := RECOG.PolProductMod(r, u, f)[1];

  theta := PrimitiveRoot(F)^((q0 - 1) / 2^S);
  c := theta^(q0 + 1);
  j := 0;
  for i in [0 .. S - 1] do
    if not IsOne((t / c^j)^(2^(S - 1 - i))) then
      j := j + 2^i;
    fi;
  od;
  if IsEvenInt(j) then
    return r / c^(j / 2);
  fi;
  return r * c^((1 - j) / 2) / theta;
end;

# [u, v] in L = F[y]/(<g>) with u^2 + u v y + v^2 = a, for a <> 0 in L and
# <g> irreducible over <F> = GF(q), q odd, other than y - 2 and y + 2; <g>
# and <a> are polynomials in the sense of RECOG.Pol. That is N(u + v x) = a
# for the norm N of K = L[x]/(x^2 - y x + 1) to L, where 1/x = y - x is the
# conjugate of x. K is a field or L + L, and N is onto in both cases.
# With q^k - 1 = 2^S Q, Q odd, and b = a N(theta), where theta = 1 if a is
# a square of L and theta = x + c with a non-square norm c^2 + c y + 1
# otherwise: w = b^((Q-1)/2) has w^2 b = t in the Sylow 2-subgroup of L^*,
# and the Tonelli-Shanks loop makes t = 1. Then N(a w theta) = a.
# The loop needs an element of order 2^(i+1) if t has order 2^i: from F if
# 2^(i+1) divides q - 1, as for odd k, else from another power d^Q of a
# non-square d of L. An element of L is a square if and only if its norm
# to F is one, and that norm is a resultant. So there is one power with
# an exponent of the size of |L|, or two, and they are taken with the
# matrix of the Frobenius map of L.
RECOG.Form_QuadraticNormPreimage := function(F, g, a)
  local q, k, one, mul, frob, power, y, isSquare, enum, nonSquareNorm, c, b,
        d, Q, S, s0, order, w, t, i, M, z;

  q := Size(F);
  k := Length(g) - 1;
  one := g{[k + 1]};
  mul := {u, v} -> RECOG.PolProductMod(u, v, g);
  # the powers with an exponent of the size of |L|
  frob := fail;
  power := function(u, e)
    if e < q^2 then
      return RECOG.PolPowerMod(u, e, g);
    elif frob = fail then
      frob := RECOG.PolFrobeniusMatrix(F, g);
    fi;
    return RECOG.PolPowerModFrobenius(F, u, e, g, frob);
  end;
  y := RECOG.PolMod(RECOG.Pol(F, [Zero(F), One(F)]), g);
  isSquare := u -> IsOne(RECOG.PolResultant(g, u)^((q - 1) / 2));

  # [c, N(x + c)] for the first c in L, in the order of the q-adic digits
  # of 1, 2, ..., with a non-square norm; for c in F that is a c with
  # g(-c - 1/c) (-c)^k a non-square of F
  enum := Enumerator(F);
  nonSquareNorm := function()
    local i, c, b;

    i := 0;
    repeat
      i := i + 1;
      c := RECOG.PolMod(RECOG.Pol(F, enum{1 + CoefficientsQadic(i, q)}), g);
      b := RECOG.PolSum(mul(RECOG.PolSum(y, c), c), one);
    until Length(b) > 0 and not isSquare(b);
    return [c, b];
  end;

  c := fail;
  b := a;
  if not isSquare(a) then
    d := nonSquareNorm();
    c := d[1];
    d := d[2];
    b := mul(a, d);
  fi;

  Q := q^k - 1;
  S := 0;
  while IsEvenInt(Q) do
    Q := Q / 2;
    S := S + 1;
  od;
  s0 := 0;
  while (q - 1) mod 2^(s0 + 1) = 0 do
    s0 := s0 + 1;
  od;
  # i for t of order 2^i
  order := function(t)
    local i;

    i := 0;
    while t <> one do
      t := mul(t, t);
      i := i + 1;
    od;
    return i;
  end;

  w := power(b, (Q - 1) / 2);
  t := mul(mul(w, w), b);
  i := order(t);
  if i > 0 then
    # z of order 2^M
    if i < s0 then
      M := s0;
      z := PrimitiveRoot(F)^((q - 1) / 2^s0) * one;
    else
      if c = fail then
        d := nonSquareNorm()[2];
      fi;
      M := S;
      z := power(d, Q);
    fi;
    while i > 0 do
      z := RECOG.PolPowerMod(z, 2^(M - i - 1), g);
      w := mul(w, z);
      z := mul(z, z);
      t := mul(t, z);
      M := i;
      i := order(t);
    od;
  fi;

  w := mul(a, w);
  if c = fail then
    return [w, g{[]}];
  fi;
  return [mul(w, c), w];
end;

# The polynomial p with p(x) p(1/x) = c N modulo <chi>, for c = 1 or c a
# non-square of <F> = GF(q), q odd, or fail. Here <chi> is squarefree and
# self-reciprocal, a polynomial in the sense of RECOG.Pol, and
# N = sum_k nu_k (x^k + x^-k) for the list <nu> of the nu_k, k >= 0.
# chi = (x - 1)^i (x + 1)^j x^m chi0(x + 1/x) with i, j <= 1, and N = n(y),
# y = x + 1/x, for a polynomial n. Modulo x - 1 and x + 1, p is a square
# root of n(2) resp. n(-2), which are made squares by c, if possible.
# Each irreducible factor g of chi0 of degree k stands for a factor
# x^k g(x + 1/x) of chi, irreducible or a product f f^dagger, and
# RECOG.Form_QuadraticNormPreimage gives p = u(y) + v(y) x modulo that in
# both cases. So the polynomial to factor has half the degree of chi, the
# pairs f, f^dagger need not be split, and the norm equations are solved
# in fields of order q^k, not q^(2k). The u and v are combined modulo chi0,
# and p is taken times x^(m-1), which has norm 1, as that is a polynomial
# in x.
RECOG.Form_ReciprocalNormRoot := function(F, chi, nu)
  local q, one, chi1, ends, eps, m, n, vals, squares, omega, p, chi0, mods,
        rems, g, a, uv, corr;

  q := Size(F);
  one := One(F);
  chi1 := chi;
  ends := [];
  for eps in [one, -one] do
    if IsZero(ValuePol(chi, eps)) then
      Add(ends, eps);
      chi1 := RECOG.PolQuotient(chi1, RECOG.Pol(F, [-eps, one]));
    fi;
  od;
  m := (Length(chi1) - 1) / 2;

  n := RECOG.PolOfReciprocalSum(
           RECOG.Pol(F, Concatenation([2 * nu[1]], nu{[2 .. Length(nu)]})));
  vals := List(ends, eps -> ValuePol(n, 2 * eps));
  squares := Set(vals, v -> v^((q - 1) / 2));
  if Length(squares) > 1 or Zero(F) in squares then
    return fail;
  elif squares = [-one] then
    omega := PrimitiveRoot(F);
    n := omega * n;
    vals := omega * vals;
  fi;

  if m = 0 then
    p := Zero(F) * chi{[1]};
  else
    chi0 := RECOG.PolOfReciprocalSum(chi1{[m + 1 .. 2 * m + 1]});
    n := RECOG.PolMod(n, chi0);
    mods := RECOG.PolFactorsSquarefree(F, chi0);
    rems := [];
    for g in mods do
      a := RECOG.PolMod(n, g);
      if Length(a) = 0 then
        return fail;
      fi;
      Add(rems, RECOG.Form_QuadraticNormPreimage(F, g, a));
    od;
    uv := RECOG.PolChineseRemainder(chi0, mods, rems);
    p := RECOG.PolSum(
             ShiftedCoeffs(RECOG.PolAtReciprocalSum(F, uv[2], m - 1), 1),
             RECOG.PolAtReciprocalSum(F, uv[1], m - 1));
  fi;

  # p + chi1 l with (p + chi1 l)(eps)^2 = n(2 eps), l of degree 0 or 1
  if Length(ends) > 0 then
    corr := List([1 .. Length(ends)],
                 i -> (RootFFE(F, vals[i], 2) - ValuePol(p, ends[i]))
                      / ValuePol(chi1, ends[i]));
    if Length(ends) = 2 then
      corr := [(corr[1] + corr[2]) / 2, (corr[1] - corr[2]) / 2];
    fi;
    corr := RECOG.Pol(F, corr);
    if Length(corr) > 0 then
      AddCoeffs(p, ProductCoeffs(chi1, corr));
    fi;
  fi;
  ShrinkRowVector(p);
  return p;
end;

# The polynomial p with p p^dagger = N modulo <chi>, for <F> = GF(q0^2), q0
# odd, a^dagger = a^sigma(1/x) with sigma: c -> c^q0 on the coefficients,
# chi = chi^dagger squarefree and N = N^dagger; <chi> and <N> are
# polynomials in the sense of RECOG.Pol. For a pair of irreducible factors
# f <> f^dagger of chi, p is N modulo f and 1 modulo f^dagger; for
# f = f^dagger it is from RECOG.Form_NormPreimage, or 0 if f divides N.
RECOG.Form_UnitaryNormRoot := function(F, chi, N)
  local q0, mods, rems, f, fs, a;

  q0 := RootInt(Size(F));
  mods := [];
  rems := [];
  for f in RECOG.PolFactorsSquarefree(F, chi) do
    if f in mods then
      continue;
    fi;
    fs := RECOG.Pol(F, Reversed(List(f, c -> c^q0)));
    fs := fs / fs[Length(fs)];
    Add(mods, f);
    a := RECOG.PolMod(N, f);
    if fs = f and Length(a) = 0 then
      Add(rems, [a]);
    elif fs = f then
      Add(rems, [RECOG.Form_NormPreimage(F, f, a)]);
    else
      Add(rems, [a]);
      Add(mods, fs);
      Add(rems, [fs{[Length(fs)]}]);
    fi;
  od;
  return RECOG.PolChineseRemainder(chi, mods, rems)[1];
end;

# A p with p p^dagger = <N> in A = F[x]/(<chi>), a^dagger = a(x^-1), for
# <F> of characteristic 2, <chi> monic and self-reciprocal, and <N> a
# self-adjoint unit; or fail. For squarefree chi, p is the square root of
# N. Otherwise A splits by chi = (x + 1)^(2k) chi' with chi'(1) <> 0:
# - modulo chi', t = x + x^-1 is a unit; p starts as the square root of N
#   modulo the squarefree part of chi', and p -> p (1 + x eta) with
#   eta = R / (p p^dagger t), R = p p^dagger + N, replaces R by
#   p p^dagger eta^2, so R vanishes after log_2 of the multiplicities steps;
# - modulo (x + 1)^(2k), A = B + B x with B = F[t], t^k = 0, and
#   p = a + b x has p p^dagger = a^2 + b^2 + a b t in B. If N lies in B,
#   the coefficients of t^0 and t^1 give a_0 + b_0 = sqrt(N_0) and an
#   Artin-Schreier equation for a_0, the others are linear in a_i, b_i.
RECOG.Form_Char2NormRoot := function(F, N, chi)
  local q, x, monic, radical, star, lift, local1, rest, e, mods, rems;

  q := Size(F);
  x := RECOG.Pol(F, [Zero(F), One(F)]);
  monic := f -> f / f[Length(f)];
  if Length(GcdCoeffs(chi, RECOG.Pol(F, List([2 .. Length(chi)],
             i -> (i - 1) * chi[i])))) = 1 then
    return RECOG.PolSquareRootMod(F, N, chi);
  fi;

  # the product of the distinct monic irreducible factors of <f>
  radical := function(f)
    local d, g, w, h;
    d := RECOG.Pol(F, List([2 .. Length(f)], i -> (i - 1) * f[i]));
    if Length(d) = 0 then
      # f = h^2
      h := List(f{[1, 3 .. Length(f)]}, c -> RECOG.SqrtFFE2(c, q));
      return radical(RECOG.Pol(F, h));
    fi;
    g := monic(GcdCoeffs(f, d));
    if Length(g) = 1 then
      return f;
    fi;
    w := RECOG.PolQuotient(f, g);
    h := radical(g);
    return RECOG.PolQuotient(ProductCoeffs(w, h), monic(GcdCoeffs(w, h)));
  end;

  # u^dagger modulo <f> of degree n, with w = x^(1-n) modulo f
  star := function(u, f, w)
    u := ShallowCopy(u);
    PadCoeffs(u, Length(f) - 1);
    return RECOG.PolProductMod(RECOG.Pol(F, Reversed(u)), w, f);
  end;

  # p modulo <f>, f(1) <> 0
  lift := function(N, f)
    local s, xinv, w, t, p, nn, R, eta, i;
    s := radical(f);
    if Length(s) = Length(f) then
      return RECOG.PolSquareRootMod(F, N, f);
    fi;
    xinv := RECOG.PolInverseMod(x, f);
    w := RECOG.PolPowerMod(xinv, Length(f) - 2, f);
    t := RECOG.PolSum(RECOG.PolMod(x, f), xinv);
    p := RECOG.PolSquareRootMod(F, RECOG.PolMod(N, s), s);
    for i in [0 .. Length(f)] do
      nn := RECOG.PolProductMod(p, star(p, f, w), f);
      R := RECOG.PolSum(nn, N);
      if Length(R) = 0 then
        return p;
      fi;
      eta := RECOG.PolProductMod(R, RECOG.PolInverseMod(
                 RECOG.PolProductMod(nn, t, f), f), f);
      p := RECOG.PolSum(p, RECOG.PolProductMod(p,
               RECOG.PolProductMod(x, eta, f), f));
    od;
    return fail;
  end;

  # p modulo f = (x + 1)^(2k)
  local1 := function(N, k)
    local f, xinv, w, t, tp, i, rows, sol, alpha, a, b, s0, z, l, rhs, p;
    f := RECOG.Pol(F, CoefficientsOfUnivariatePolynomial(
             (Indeterminate(F) + One(F))^(2 * k)));
    xinv := RECOG.PolInverseMod(x, f);
    w := RECOG.PolPowerMod(xinv, 2 * k - 1, f);
    t := RECOG.PolSum(x, xinv);
    tp := [f{[Length(f)]}];
    for i in [2 .. k] do
      tp[i] := RECOG.PolProductMod(tp[i - 1], t, f);
    od;
    rows := Concatenation(tp,
                List(tp, u -> RECOG.PolProductMod(u, x, f)));
    rows := List(rows, function(u)
      u := ShallowCopy(u);
      PadCoeffs(u, 2 * k);
      return u;
    end);
    sol := ShallowCopy(N);
    PadCoeffs(sol, 2 * k);
    sol := SolutionMat(rows, sol);
    alpha := sol{[1 .. k]};
    if not IsZero(sol{[k + 1 .. 2 * k]}) then
      return fail;
    fi;

    # alpha[i + 1], a[i + 1], b[i + 1]: the coefficients of t^i
    a := ListWithIdenticalEntries(k, Zero(F));
    b := ShallowCopy(a);
    s0 := RECOG.SqrtFFE2(alpha[1], q);
    if k = 1 then
      a[1] := s0;
    else
      # a_0 b_0 = alpha_1, a_0 = z s0 with z^2 + z = alpha_1 / s0^2
      z := RootsOfUPol(F, UnivariatePolynomial(F,
                                [alpha[2] / s0^2, One(F), One(F)]));
      if Length(z) = 0 then
        return fail;
      fi;
      a[1] := z[1] * s0;
      b[1] := s0 + a[1];
      # level l fixes a_(l-1), b_(l-1)
      for l in [2 .. k - 1] do
        rhs := alpha[l + 1];
        if l = 2 then
          # (a_1 + b_1)^2 + a_0 b_1 + a_1 b_0 with a_1 = b_1
          a[2] := rhs / s0;
          b[2] := a[2];
          continue;
        fi;
        if IsEvenInt(l) then
          rhs := rhs + (a[l / 2 + 1] + b[l / 2 + 1])^2;
        fi;
        for i in [1 .. l - 2] do
          rhs := rhs + a[i + 1] * b[l - i];
        od;
        if IsZero(a[1]) then
          a[l] := rhs / b[1];
        else
          b[l] := rhs / a[1];
        fi;
      od;
    fi;
    p := f{[]};
    for i in [1 .. k] do
      p := RECOG.PolSum(p, RECOG.PolSum(a[i] * tp[i],
               RECOG.PolProductMod(b[i] * tp[i], x, f)));
    od;
    if RECOG.PolProductMod(p, star(p, f, w), f) <> RECOG.PolMod(N, f) then
      return fail;
    fi;
    return p;
  end;

  rest := chi;
  e := 0;
  while IsZero(Sum(rest)) do
    rest := RECOG.PolQuotient(rest, RECOG.Pol(F, [One(F), One(F)]));
    e := e + 1;
  od;
  mods := [];
  rems := [];
  if Length(rest) > 1 then
    Add(mods, rest);
    Add(rems, [lift(RECOG.PolMod(N, rest), rest)]);
  fi;
  if e > 0 then
    Add(mods, RECOG.PolQuotient(chi, rest));
    Add(rems, [local1(RECOG.PolMod(N, mods[Length(mods)]), e / 2)]);
  fi;
  if fail in List(rems, r -> r[1]) then
    return fail;
  fi;
  return RECOG.PolChineseRemainder(chi, mods, rems)[1];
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
# sigma, with a one-dimensional solution space <N0> in general, and the
# norm equation p p^dagger = N0 is solved by
# - RECOG.Form_ReciprocalNormRoot for Sp and O with q odd, which factors a
#   polynomial of half the degree of chi;
# - RECOG.Form_UnitaryNormRoot for SU with q odd, which factors chi;
# - RECOG.Form_Char2NormRoot for q even: a square root in A for squarefree
#   chi, without any factorisation.
# In characteristic 2, chi may have repeated factors, also x + 1, for
# "Sp"; for "O+", chi must not have the root 1, and the optional argument
# is Q(c). There N = nu_0 + sum_(k>0) nu_k (x^k + x^-k): the conditions for
# j > 0 are those above without the term phi(x^0) for nu_0, and for O+,
# Q(e) = nu_0 Q(c) + sum_(k>0) nu_k phi(x^k) replaces phi(N) = 0.
RECOG.Form_IsotropicKrylovPolynomial := function(phi, F, chi, type, Qc...)
  local n, m, q, q0, P, Pc, o, ph, slice, F0, omega, M, A, B, Ac, Bc, z, b,
        row, k, nu, cands, top, xi, N, a, even;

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

  # P[i + o] = phi(x^i) for -m <= i <= n, where phi(x^-i) = beta(c h^i, c)
  # is -phi(x^i), phi(x^i)^sigma resp. phi(x^i); compressed, so that the
  # rows of the linear system below are sums of two slices of P
  if type = "SU" then
    P := List(phi{[m + 1, m .. 2]}, z -> z^q0);
  elif type = "O+" then
    P := phi{[m + 1, m .. 2]};
  else
    P := -phi{[m + 1, m .. 2]};
  fi;
  P := Concatenation(P, phi);
  ConvertToVectorRep(P, q);
  o := m + 1;
  ph := i -> P[i + o];
  slice := {i, l} -> P{[i + o .. i + o + l - 1]};

  # N = sum_k (nu_k x^k + nu_k^sigma x^-k), 0 <= k <= m, with
  # phi(N x^j) = 0 for 0 <= j < m, as GF(q0)-linear equations in the
  # coordinates of the nu_k in the basis 1, omega of F over GF(q0); for Sp
  # omega = 0, nu_m = 0, and phi(N) = 0 holds already. Row k of the system
  # is the list of the phi(x^(k+j)) + phi(x^(j-k)), j = 0, 1, ...
  if type = "SU" then
    # z = a + b omega with b = (z - z^sigma) / (omega - omega^sigma), the
    # z^sigma from the conjugate list Pc; equations: all a, then all b
    omega := PrimitiveRoot(F);
    F0 := (omega - omega^q0)^-1;
    Pc := List(P, z -> z^q0);
    ConvertToVectorRep(Pc, q);
    M := [];
    for k in [0 .. m] do
      A := slice(k, m);
      B := slice(-k, m);
      Ac := Pc{[k + o .. k + o + m - 1]};
      Bc := Pc{[-k + o .. -k + o + m - 1]};
      for nu in [One(F), omega] do
        z := nu^q0 * A + nu * B;
        b := (z - nu * Ac - nu^q0 * Bc) * F0;
        row := Concatenation(z - omega * b, b);
        ConvertToVectorRep(row, q0);
        Add(M, row);
      od;
    od;
    cands := List(NullspaceMat(M), v -> List([0 .. m],
                  k -> v[2 * k + 1] * One(F) + v[2 * k + 2] * omega));
    if IsOddInt(n) then
      cands := Concatenation(cands, List(Combinations(cands, 2), Sum));
    fi;
  elif type = "O+" then
    # phi(N x^j) = 0 for 0 <= j < m - 1; the value at m - 1 is tested below
    M := List([0 .. m - 1], k -> slice(k, m - 1) + slice(-k, m - 1));
    if even then
      M[1] := slice(0, m - 1);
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
    M := List([0 .. m - 1], k -> slice(k + 1, m - 1) + slice(1 - k, m - 1));
    if even then
      M[1] := slice(1, m - 1);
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
  chi := RECOG.Pol(F, CoefficientsOfUnivariatePolynomial(chi));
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
    elif type <> "SU" and IsOddInt(q) then
      return RECOG.Form_ReciprocalNormRoot(F, chi, nu);
    fi;

    # N = x^-m sum_k (nu_k x^(m+k) + nu_k^sigma x^(m-k)) modulo chi
    N := ListWithIdenticalEntries(2 * m + 1, Zero(F));
    for k in [0 .. m] do
      N[m + 1 + k] := nu[k + 1];
      N[m + 1 - k] := N[m + 1 - k] + nu[k + 1]^q0;
    od;
    if even then
      N[m + 1] := nu[1];
    fi;
    xi := -chi{[2 .. n + 1]} / chi[1];
    N := RECOG.PolProductMod(RECOG.Pol(F, N), RECOG.PolPowerMod(xi, m, chi),
                             chi);
    # for odd n, the solution space gives no unit by itself
    if Length(N) = 0 or (IsOddInt(n) and type = "SU"
                         and Length(GcdCoeffs(N, chi)) > 1) then
      continue;
    elif IsEvenInt(q) then
      return RECOG.Form_Char2NormRoot(F, N, chi);
    fi;
    return RECOG.Form_UnitaryNormRoot(F, chi, N);
  od;
  return fail;
end;
