gap> blocks := [ [ 1 .. 2 ], [ 3 .. 4 ], [ 5 .. 6 ] ];;
gap> lower := IdentityMat(6, GF(3));;
gap> lower[3,1] := Z(3)^0;; lower[5,2] := Z(3)^0;; lower[6,4] := Z(3)^0;;
gap> RECOG.IsBlockLowerTriangularWithBlocks(lower, blocks);
true
gap> upper := StructuralCopy(lower);;
gap> upper[2,3] := Z(3)^0;;
gap> RECOG.IsBlockLowerTriangularWithBlocks(upper, blocks);
false
gap> diag := IdentityMat(6, GF(3));;
gap> RECOG.IsDiagonalBlockOfMatrix(diag, [ 3 .. 4 ]);
true
gap> above := StructuralCopy(diag);;
gap> above[2,3] := Z(3)^0;;
gap> RECOG.IsDiagonalBlockOfMatrix(above, [ 3 .. 4 ]);
false
gap> left := StructuralCopy(diag);;
gap> left[3,2] := Z(3)^0;;
gap> RECOG.IsDiagonalBlockOfMatrix(left, [ 3 .. 4 ]);
false
gap> right := StructuralCopy(diag);;
gap> right[4,5] := Z(3)^0;;
gap> RECOG.IsDiagonalBlockOfMatrix(right, [ 3 .. 4 ]);
false
gap> below := StructuralCopy(diag);;
gap> below[5,4] := Z(3)^0;;
gap> RECOG.IsDiagonalBlockOfMatrix(below, [ 3 .. 4 ]);
false

# The Borel subgroup of SU(3,32) as ClassicalMaximals 1.1 gives it, two
# identity generators included; projectively of order 2^20 * 341. Random
# kernel elements can stay in a subspace of the first layer of its
# unipotent radical; with seed 1 recognition reported half the order, with
# seed 14 it gave up.
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> z := Z(2^10);; o := z^0;; n := 0*z;;
gap> G := Group(
>   [ [ o, n, n ], [ n, o, n ], [ n, n, o ] ],
>   [ [ o, n, n ], [ n, o, n ], [ n, n, o ] ],
>   [ [ o, n, n ], [ n, o, n ], [ o, n, o ] ],
>   [ [ o, n, n ], [ o, o, n ], [ z, o, o ] ],
>   [ [ z, n, n ], [ n, z^31, n ], [ n, n, z^991 ] ]);;
gap> ForAll([1..20], function(seed)
>   local ri;
>   Reset(GlobalMersenneTwister, seed);
>   Reset(GlobalRandomSource, seed);
>   ri := RecogniseProjectiveGroup(G);
>   return IsReady(ri) and Size(ri) = 2^20 * 341;
> end);
true

# A subgroup of order 36 of GL(3,3); random kernel elements missed a
# direction for one of the seeds 1..50.
gap> G := Group(Z(3)^0 * [
>   [ [ 1, 0, 2 ], [ 0, 1, 0 ], [ 0, 0, 1 ] ],
>   [ [ 1, 2, 0 ], [ 0, 1, 0 ], [ 0, 0, 1 ] ],
>   [ [ 2, 2, 0 ], [ 0, 1, 0 ], [ 0, 0, 1 ] ],
>   [ [ 2, 0, 0 ], [ 0, 2, 0 ], [ 0, 0, 2 ] ] ]);;
gap> ForAll([1..50], function(seed)
>   local ri;
>   Reset(GlobalMersenneTwister, seed);
>   Reset(GlobalRandomSource, seed);
>   ri := RecogniseProjectiveGroup(G);
>   return IsReady(ri) and Size(ri) = 18;
> end);
true
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
