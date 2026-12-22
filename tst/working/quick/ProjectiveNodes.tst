#@local oldInfoLevel, ri, x
gap> START_TEST("ProjectiveNodes.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);

# A group of projective matrices is recognised projectively
gap> ri := RecogniseGroup(RECOG.ProjectiveGroup(SL(3,5)));;
gap> Size(ri);
372000
gap> IsProjectiveMatrixGroup(Grp(ri)) and ForAll(NiceGens(ri), IsProjectiveMatrix);
true

# GoProjective keeps the compressed storage of its input
gap> ri := RecogniseGroup(SL(3,7));;
gap> fhmethsel(ri).successMethod;
"GoProjective"
gap> x := PseudoRandom(SL(3,7));;
gap> Is8BitMatrixRep(x) and Is8BitMatrixRep(Matrix(ImageElm(Homom(ri), x)));
true

# The methods for projective groups need projective matrices
gap> RecogniseGeneric(SL(3,5), FindHomDbProjective, "", rec());
Error, <H> must be a group of projective matrices
gap> RecogniseGroup(FreeGroup(1));
Error, Only permutation, matrix and projective matrix groups are supported

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("ProjectiveNodes.tst");
