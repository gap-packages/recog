gap> START_TEST("ProjImprimitiveLargeField.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);

# D247 acts on the homogeneous components of a normal subgroup. Over GF(729)
# there is no compressed representation, so its orbit points are plain
# lists; images under matrices with entries in a subfield could be
# compressed over that subfield, and the hash did not find them. The group is
# GU(1,27) wr S3, as ClassicalMaximals gives the imprimitive maximal subgroup
# of SU(3,27); it failed for seeds 3, 21, 27 and 18 (projective).
gap> w := Z(729)^26;;
gap> G := Group(
>      ImmutableMatrix(GF(3), PermutationMat((1,2,3), 3, GF(3))),
>      ImmutableMatrix(GF(3), PermutationMat((1,2), 3, GF(3))),
>      DiagonalMat([w, w^0, w^0]));;
gap> ForAll([1..30], function(seed)
>   local ri;
>   Reset(GlobalMersenneTwister, seed);
>   Reset(GlobalRandomSource, seed);
>   ri := RecogniseGroup(G);
>   return IsReady(ri) and Size(ri) = 28^3 * 6;
> end);
true
gap> ForAll([1..20], function(seed)
>   Reset(GlobalMersenneTwister, seed);
>   Reset(GlobalRandomSource, seed);
>   return IsReady(RecogniseProjectiveGroup(G));
> end);
true

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("ProjImprimitiveLargeField.tst");
