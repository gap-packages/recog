gap> h := GL(4,3^2);;
gap> x := PseudoRandom(GL(4,3^4));;
gap> gens := List(GeneratorsOfGroup(h),y->y^x);;
gap> g := GroupWithGenerators(gens);;
gap> ri := RECOG.TestGroup(g,true,Size(PGL(4,3^2)));;

# A projective node may get an element times a scalar from the larger field,
# for example from BlocksModScalars, which does not scale its blocks.
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> Reset(GlobalMersenneTwister, 1);; Reset(GlobalRandomSource, 1);;
gap> x := PseudoRandom(GL(2,9));;
gap> g := GroupWithGenerators(List(GeneratorsOfGroup(GL(2,3)), y -> y^x));;
gap> ri := RecogniseProjectiveGroup(g);;
gap> fhmethsel(ri).successMethod;
"Subfield"
gap> ForAll(GeneratorsOfGroup(g), y -> SLPforElement(ri, Z(9) * y) <> fail);
true
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
