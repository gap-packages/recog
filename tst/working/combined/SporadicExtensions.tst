# NameSporadic on the automorphism groups of the sporadic groups, the Tits
# group and its automorphism group
gap> TestSporadic := function(name)
>     local g, ri;
>     g := AtlasGenerators(name,1).generators;
>     g := Group(g);
>     ri := RecogNode(g,IsMatrixGroup(g));
>     return FindHomMethodsProjective.NameSporadic(ri : DEBUGRECOGSPORADICS);
> end;;

#
gap> TestSporadic("M12.2");
[ "M12.2" ]
gap> TestSporadic("M22.2");
[ "M22.2" ]
gap> TestSporadic("J2.2");
[ "J2.2" ]
gap> TestSporadic("McL.2");
[ "McL.2" ]
gap> TestSporadic("Suz.2");
[ "Suz.2" ]
gap> TestSporadic("Fi22.2");
[ "Fi22.2" ]
gap> TestSporadic("J3.2");
[ "J3.2" ]
gap> TestSporadic("2F4(2)'");
[ "2F4(2)'" ]
gap> TestSporadic("He.2");
[ "He.2" ]
gap> TestSporadic("Fi24'.2");
[ "Fi24'.2" ]
gap> TestSporadic("2F4(2)'.2");
[ "2F4(2)'.2" ]
gap> TestSporadic("HS.2");
[ "HS.2" ]
gap> TestSporadic("ON.2");
[ "ON.2" ]

# 1140000 points
#@if not IsBound(RECOG_TEST_SUITE) or RECOG_TEST_SUITE = "slow"
gap> TestSporadic("HN.2");
[ "HN.2" ]
#@fi
