#@local G, std, r, slp, x, ok, ri, oldInfoLevel, lim
gap> START_TEST("ProjSporadicRyba.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);

# Constructive membership by involution centralisers, in M11 (one class of
# involutions) and M12 (two classes), up to scalars
gap> G := AtlasGroup("M11", Dimension, 10, Characteristic, 2);;
gap> std := StandardGeneratorsData(GeneratorsOfGroup(G), "M11" : projective);;
gap> r := RECOG.RybaSetup(std.stdgens, [ 48 ]);;
gap> ok := true;;
gap> for x in List([1 .. 20], i -> PseudoRandom(G)) do
>   slp := RECOG.RybaSLP(r, x);
>   ok := ok and slp <> fail and
>         RECOG.IsScalarMat(ResultOfStraightLineProgram(slp, std.stdgens)
>                           / x) <> false;
> od;
gap> ok;
true
gap> Length(r.cents);
1
gap> G := AtlasGroup("M12", Dimension, 10, Characteristic, 2);;
gap> std := StandardGeneratorsData(GeneratorsOfGroup(G), "M12" : projective);;
gap> r := RECOG.RybaSetup(std.stdgens * Z(4), [ 240, 192 ]);;
gap> ok := true;;
gap> for x in List([1 .. 20], i -> PseudoRandom(G)) do
>   slp := RECOG.RybaSLP(r, x * Z(4)^2);
>   ok := ok and slp <> fail and
>         RECOG.IsScalarMat(ResultOfStraightLineProgram(slp, std.stdgens)
>                           / x) <> false;
> od;
gap> ok;
true

# An element outside the group has no SLP
gap> RECOG.RybaSLP(r, PseudoRandom(GL(10, 2)));
fail

# The leaf: standard generators are the nice generators
gap> G := AtlasGroup("M11", Dimension, 10, Characteristic, 2);;
gap> ri := RecogNode(G, true);;
gap> RECOG.RybaLeaf(ri, "M11") = Success;
true
gap> Size(ri);
7920
gap> LeafData(ri).factors[1].name;
"M11"
gap> RECOG.CheckLeafData(ri);
true
gap> std := ResultOfStraightLineProgram(slptonice(ri), GeneratorsOfGroup(G));;
gap> ForAll([1 .. 10], function(i)
>   x := PseudoRandom(G);
>   return RECOG.IsScalarMat(ResultOfStraightLineProgram(
>              SLPforElement(ri, x), std) / x) <> false;
> end);
true

# NameSporadic falls back to the leaf when the hint fails
gap> ri := RecogNode(G, true);;
gap> lim := GENSS.OrbitLengthLimit;;
gap> GENSS.OrbitLengthLimit := 10;;
gap> FindHomMethodsProjective.NameSporadic(ri) = Success;
true
gap> GENSS.OrbitLengthLimit := lim;;
gap> ri!.comment;
"M11 (Ryba)"
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("ProjSporadicRyba.tst");
