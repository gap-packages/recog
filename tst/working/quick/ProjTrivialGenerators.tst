# The Borel subgroup of SU(3,32) as ClassicalMaximals 1.1 gives it, two
# identity generators included; projectively of order 2^20 * 341. With the
# identities in the product replacer, random kernel elements stayed in a
# subspace of the first layer: with seed 1 recognition reported half the
# order, with seed 14 it gave up.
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
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
