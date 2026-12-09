#@local ri, lim
gap> START_TEST("ProjNameSporadic.tst");

# A hint whose stabiliser chain finds no orbit within the limit fails
# temporarily instead of raising an error
gap> ri := RecogNode(AtlasGroup("M11", Dimension, 10, Characteristic, 2), true);;
gap> lim := GENSS.OrbitLengthLimit;;
gap> GENSS.OrbitLengthLimit := 10;;
gap> LookupHintForSimple(ri, Grp(ri), "M11") = TemporaryFailure;
true
gap> GENSS.OrbitLengthLimit := lim;;

#
gap> STOP_TEST("ProjNameSporadic.tst");
