#@local G, ri, leaf, oldInfoLevel
gap> START_TEST("ProjSporadicRyba.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);

# J4 has no stabiliser chain hint that finishes. Its presentation is for
# another standardization than the black-box finder.
gap> G := AtlasGroup("J4", Dimension, 112);;
gap> ri := RECOG.TestGroup(G, false, 86775571046077562880, rec(inTests := 10));;
gap> leaf := ImageRecogNode(ri);;
gap> leaf!.comment;
"J4 (Ryba)"
gap> LeafData(leaf).proven;
true
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("ProjSporadicRyba.tst");
