#@local ri, rank, lim
gap> START_TEST("ProjNameSporadic.tst");

# NameSporadic stops sampling once M11 is the only plausible name
gap> ri := RecogNode(AtlasGroup("M11", NrMovedPoints, 11), false);;
gap> FindHomMethodsProjective.NameSporadic(ri : DEBUGRECOGSPORADICS);
[ "M11" ]
gap> ri!.randopt.NameSporadic < 250;
true

# and gives up on a group as soon as an order fits no sporadic group
gap> ri := RecogNode(SL(4, 7), true);;
gap> FindHomMethodsProjective.NameSporadic(ri) = NeverApplicable;
true
gap> ri!.randopt.NameSporadic < 50;
true

# NameSporadic runs before the methods that are expensive on sporadic groups
gap> rank := name -> First(FindHomDbProjective,
>                          m -> Stamp(m.method) = name).rank;;
gap> ForAll(["ClassicalNatural", "Subfield", "C3C5", "C6", "D247",
>            "AltSymBBByDegree", "SnAnUnknownDegree", "TensorDecomposable",
>            "FindElmOfEvenNormal", "LowIndex"],
>           name -> rank("NameSporadic") > rank(name));
true

# A hint whose stabiliser chain finds no orbit within the limit fails
# temporarily instead of raising an error
gap> ri := RecogNode(AtlasGroup("M11", Dimension, 10, Characteristic, 2), true);;
gap> lim := GENSS.OrbitLengthLimit;;
gap> GENSS.OrbitLengthLimit := 10;;
gap> LookupHintForSimple(ri, Grp(ri), "M11") = TemporaryFailure;
true
gap> GENSS.OrbitLengthLimit := lim;;

# The hint for G.2 skips the maximal subgroup G: where G is reducible, its
# orbit of length 2 leaves the whole chain to genss, which finds no short orbit
gap> ri := RecogNode(AtlasGroup("HS.2", Dimension, 22, Characteristic, 2), true);;
gap> GENSS.OrbitLengthLimit := 1000;;
gap> LookupHintForSimple(ri, Grp(ri), "HS.2") = Success;
true
gap> Size(ri);
88704000
gap> GENSS.OrbitLengthLimit := lim;;

#
gap> STOP_TEST("ProjNameSporadic.tst");
