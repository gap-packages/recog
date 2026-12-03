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
##  Conjugation by monomial matrices, for the rewriting of classical groups
##  in their natural representation (see SL/Rewrite.gi).
##
#############################################################################

# Given a monomial matrix <P>, return a record suitable as input for
# RECOG.MonomialConjugate, with components `pi` and `c` such that
# P[i, pi[i]] = lambda c[i], where lambda is the most frequent nonzero
# entry of P, and `scaled`, the i with c[i] <> 1. Conjugation by P does
# not see the scalar lambda, and dividing by it makes most c[i] equal to 1.
RECOG.MonomialData := function(P)
  local n, pi, c, counts, maxcount, lambda;

  n := NrRows(P);
  pi := List([1 .. n], i -> PositionNonZeroInRow(P, i));
  c := List([1 .. n], i -> P[i, pi[i]]);
  counts := Collected(c);
  maxcount := Maximum(List(counts, y -> y[2]));
  lambda := First(counts, x -> x[2] = maxcount)[1];
  c := c / lambda;
  return rec( pi := pi, c := c,
              scaled := Filtered([1 .. n], i -> not IsOne(c[i])) );
end;

# Given a square matrix <M>, and a record <mon> as computed by
# RECOG.MonomialData for a monomial matrix P, return P M P^-1 as a new
# list of mutable rows: the entry [i, j] is c[i] M[pi[i], pi[j]] c[j]^-1.
# It costs O(n) per row of M and per entry of mon.scaled.
RECOG.MonomialConjugate := function(M, mon)
  local N, i, c, row;

  N := M{mon.pi}{mon.pi};
  for i in mon.scaled do
    MultVector(N[i], mon.c[i]);
  od;
  for i in mon.scaled do
    c := mon.c[i]^-1;
    for row in N do
      row[i] := row[i] * c;
    od;
  od;
  return N;
end;
