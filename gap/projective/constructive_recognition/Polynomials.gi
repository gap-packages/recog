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
##  Factorisation of squarefree polynomials over finite fields of odd
##  characteristic. `Factors` of GAP 4.16 is about 10 times slower; GAP PRs
##  #6909, #6910 and #6912 close the gap. Once recog requires a GAP with
##  them, use Factors(PolynomialRing(F), f) instead.
##
#############################################################################

# The monic irreducible factors of the monic squarefree polynomial <pol>
# over <F>, of odd characteristic, in the indeterminate of <pol>, by Berlekamp's algorithm. The
# polynomials v with v^q = v modulo f form an F-algebra B, isomorphic to
# F^r for the r irreducible factors of f: the kernel of Q - 1 for the matrix
# Q of the Frobenius map of F[x]/(f). A v in B is a constant c_i modulo the
# i-th factor, and gcd(f, (v + s)^((q-1)/2) - 1) collects the factors with
# c_i + s a nonzero square. A divisor g of f is irreducible if and only if
# all of B is constant modulo g.
# No random numbers are drawn. The cost is that of echelonising a matrix of
# n = deg f rows, where `Factors` takes up to n/2 powers x^(q^i) modulo f
# and as many gcds, and then splits the factors of equal degree.
# The computation is on coefficient lists, lowest degree first, compressed
# for q <= 256, where the kernel does the arithmetic.
RECOG.PolFactorsSquarefree := function(F, pol)
  local q, one, coeffs, remainder, quotient, powerMod, f, n, w, rows, xq,
        i, M, rank, pivots, cols, basis, j, v, omega, split;

  q := Size(F);
  one := One(F);
  coeffs := function(c)
    c := PlainListCopy(c);
    ConvertToVectorRep(c, q);
    ShrinkRowVector(c);
    return c;
  end;
  remainder := function(u, g)
    if Length(u) < Length(g) then
      return u;
    fi;
    u := ShallowCopy(u);
    ReduceCoeffs(u, g);
    ShrinkRowVector(u);
    return u;
  end;
  quotient := function(u, g)
    u := QuotRemCoeffs(ShallowCopy(u), g)[1];
    ShrinkRowVector(u);
    return u;
  end;
  powerMod := function(u, e, g)
    u := ShallowCopy(PowerModCoeffs(u, e, g));
    ShrinkRowVector(u);
    return u;
  end;

  f := coeffs(CoefficientsOfUnivariatePolynomial(pol));
  n := Length(f) - 1;
  if n <= 1 then
    return [pol];
  fi;

  # Q: its rows are the x^(q i) modulo f, 0 <= i < n. A shift by q costs q
  # elimination steps, a product with x^q about n.
  w := f{[n + 1]};
  PadCoeffs(w, n);
  rows := [w];
  if q > n then
    xq := powerMod(coeffs([Zero(F), one]), q, f);
  fi;
  for i in [2 .. n] do
    if q > n then
      w := ProductCoeffs(w, xq);
    else
      w := ShiftedCoeffs(w, q);
    fi;
    ReduceCoeffs(w, f);
    PadCoeffs(w, n);
    if Length(w) > n then
      w := w{[1 .. n]};
    fi;
    Add(rows, w);
  od;
  ConvertToMatrixRep(rows, q);

  # B = { v : v (Q - 1) = 0 }, from the reduced echelon form of the
  # transposed matrix: one basis vector for each column without pivot. The
  # first column is zero, which gives the constants; the other basis
  # vectors have constant term 0
  M := MutableCopyMat(TransposedMat(rows));
  for i in [1 .. n] do
    M[i, i] := M[i, i] - one;
  od;
  TriangulizeMat(M);
  rank := n;
  while rank > 0 and IsZero(M[rank]) do
    rank := rank - 1;
  od;
  if rank = n - 1 then
    return [pol];
  fi;
  pivots := List([1 .. rank], i -> PositionNonZero(M[i]));
  cols := TransposedMat(M);
  basis := [];
  for j in Difference([2 .. n], pivots) do
    v := ZeroMutable(cols[1]);
    v{pivots} := -cols[j]{[1 .. rank]};
    v[j] := one;
    ShrinkRowVector(v);
    Add(basis, v);
  od;

  # the irreducible factors of the divisor g of f
  omega := PrimitiveRoot(F);
  split := function(g)
    local v, i, w, t, parts, rest;

    v := First(List(basis, b -> remainder(b, g)), b -> Length(b) > 1);
    if v = fail then
      return [g];
    fi;
    # the shift by -c_1 splits, so this ends
    i := -1;
    repeat
      w := ShallowCopy(v);
      if i >= 0 then
        w[1] := w[1] + omega^i;
      fi;
      i := i + 1;
      t := powerMod(w, (q - 1) / 2, g);
      w := ShallowCopy(t);
      w[1] := w[1] - one;
      ShrinkRowVector(w);
      parts := [GcdCoeffs(g, w)];
      rest := quotient(g, parts[1]);
      t[1] := t[1] + one;
      ShrinkRowVector(t);
      Add(parts, GcdCoeffs(rest, t));
      Add(parts, quotient(rest, parts[2]));
      parts := Filtered(parts, h -> Length(h) > 1);
    until Length(parts) > 1;
    return Concatenation(List(parts, split));
  end;

  return List(split(f), c -> UnivariatePolynomial(F, c,
             IndeterminateNumberOfUnivariateRationalFunction(pol)));
end;
