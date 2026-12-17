#@local fdpm, ri, level
gap> START_TEST("ProjAltSymFDPM.tst");
gap> level := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);

# An and Sn on the fully deleted permutation module, the largest composition
# factor of the permutation module; usually SnAnUnknownDegree recognises them
gap> fdpm := function(G, q)
>   local n, cf, d;
>   n := NrMovedPoints(G);
>   cf := MTX.CompositionFactors(GModuleByMats(
>           List(GeneratorsOfGroup(G), x -> PermutationMat(x, n, GF(q))), GF(q)));
>   d := Maximum(List(cf, m -> m.dimension));
>   return Group(First(cf, m -> m.dimension = d).generators);
> end;;
gap> ri := RecogniseProjectiveGroup(fdpm(AlternatingGroup(12), 5));;
gap> Size(ri) = Factorial(12) / 2;
true
gap> ri := RecogniseProjectiveGroup(fdpm(SymmetricGroup(11), 2));;
gap> Size(ri) = Factorial(11);
true

#
gap> SetInfoLevel(InfoRecog, level);
gap> STOP_TEST("ProjAltSymFDPM.tst");
