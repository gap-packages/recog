gap> START_TEST("sun.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> oldOrbInfoLevel := InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0); # genss may warn "Schreier tree is not shallow"
gap> Reset(GlobalMersenneTwister, 1);;
gap> Reset(GlobalRandomSource, 1);;

# RECOG.FindStdGensSUBase must express the standard generators of SU(4,q) as
# straight line programs in the given generators, with respect to the basis
# it returns, which is a standard basis for a multiple of the form.
gap> CheckFindStdGensSU4 := function(q)
>     local F, G, res, gens, std, form;
>     F := GF(q^2);
>     G := SU(4, q)^PseudoRandom(GL(4, F));
>     res := RECOG.FindStdGensSUBase(GeneratorsOfGroup(G), F);
>     gens := ResultOfStraightLineProgram(res.slp, GeneratorsOfGroup(G));
>     std := RECOG.ClassicalStandardGenerators("SU", 4, F).all;
>     form := RECOG.ClassicalInvariantForm("SU", GeneratorsOfGroup(G), F);
>     form := RECOG.FormGram(form, res.bas);
>     return List(gens, g -> res.bas * g * res.bas^-1) = std
>            and form = form[1, 2] * RECOG.ClassicalStandardForm("SU", 4, F);
> end;;
gap> Filtered([3, 5, 7, 9, 11, 13, 25, 27, 49, 81, 121, 243],
>             q -> not CheckFindStdGensSU4(q));
[  ]

# RECOG.SU_FinalDescent returns the standard generators of an SU(4,q) on
# the first four rows of its basis, and the identity on the others
gap> CheckFinalDescent := function(d, q)
>     local F, G, res, gens, std;
>     F := GF(q^2);
>     G := SU(d, q)^PseudoRandom(GL(d, F));
>     res := RECOG.SU_FinalDescent(GeneratorsOfGroup(G), F, 100);
>     gens := ResultOfStraightLineProgram(res.slp, GeneratorsOfGroup(G));
>     std := List(RECOG.ClassicalStandardGenerators("SU", 4, F).all,
>                 x -> DirectSumMat(x, IdentityMat(d - 4, F)));
>     return List(gens, g -> res.bas * g * res.bas^-1) = std;
> end;;
gap> Filtered([[5, 3], [6, 3], [5, 5], [6, 7], [6, 9]],
>             c -> not CallFuncList(CheckFinalDescent, c));
[  ]

# The first centraliser elements may generate too small a group, here
# that of the involution; the final descent must then take new ones
gap> bray := RECOG.CentralisingElementOfInvolution;;
gap> poor := 8;;
gap> RECOG.CentralisingElementOfInvolution := function(pr, ord, x)
>     if poor = 0 then
>       return bray(pr, ord, x);
>     fi;
>     poor := poor - 1;
>     return x;
> end;;
gap> RECOG.SU_FinalDescent(GeneratorsOfGroup(SU(5, 5)), GF(25), 100) <> fail;
true
gap> RECOG.CentralisingElementOfInvolution := bray;;

# A proper subgroup, here a cyclic one, makes the final descent return
# fail, on which the caller restarts GoingDown
gap> RECOG.SU_FinalDescent([GeneratorsOfGroup(SU(6, 3))[1]], GF(9), 10);
fail

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> STOP_TEST("sun.tst");
