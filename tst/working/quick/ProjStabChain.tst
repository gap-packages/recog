gap> ag := AtlasGenerators([ "HS", [ "HSG1-f2r20B0.m1", "HSG1-f2r20B0.m2" ], 1, 2 ]);;
gap> g := Group(ag.generators);;
gap> ri := RECOG.TestGroup(g,true,ag.size);;

# An orbit longer than the limit of genss must not raise an error
gap> limit := GENSS.OrbitLengthLimit;;
gap> GENSS.OrbitLengthLimit := 100;;
gap> level := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> levelMethSel := InfoLevel(InfoRecog_MethSel);;
gap> SetInfoLevel(InfoRecog_MethSel, 0);
gap> ri := RecogNode(Omega(7,3), true);;
gap> FindHomMethodsProjective.StabilizerChainProj(ri) = NeverApplicable;
true
gap> ri := RecogniseProjectiveGroup(Omega(7,3));;
gap> IsReady(ri);
false
gap> SetInfoLevel(InfoRecog_MethSel, levelMethSel);
gap> SetInfoLevel(InfoRecog, level);
gap> GENSS.OrbitLengthLimit := limit;;

# The generators of 2.M22 126a over GF(25) have all their entries in GF(5),
# so the start subspace of the hinted orbit is stored over GF(5), its images
# under the standard generators over GF(25). The orbit must still hash them.
gap> info := First(AllAtlasGeneratingSetInfos("2.M22", IsMatrixGroup, true),
>                  i -> i.repname = "2M22G1-f25r126aB0");;
gap> G := AtlasGroup(info.identifier);;
gap> hint := rec(name := "M22", usemax := [1], size := 443520, issimple := true);;
gap> Reset(GlobalMersenneTwister, 1);; Reset(GlobalRandomSource, 1);;
gap> ri := RecogNode(G, true);;
gap> DoHintedStabChain(ri, G, hint) = Success;
true
