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

# The same for RECOG.FindStdGens_SU and SU(d,q).
gap> CheckFindStdGens_SU := function(d, q)
>     local F, G, res, gens, std, i;
>     F := GF(q^2);
>     G := SU(d, q)^PseudoRandom(GL(d, F));
>     res := RECOG.FindStdGens_SU(G);
>     gens := ResultOfStraightLineProgram(res.slpstd, GeneratorsOfGroup(G));
>     std := RECOG.ClassicalStandardGenerators("SU", d, F).all;
>     for i in [1..Length(std)] do
>         if gens[i]^res.basi <> std[i] then
>             return Concatenation("SU(", String(d), ",", String(q),
>                                  "): generator ", String(i), " is wrong");
>         fi;
>     od;
>     return true;
> end;;
gap> List([[6,3], [8,3], [12,3], [6,5], [8,7], [6,9], [6,13], [10,11],
>          [6,25], [6,27], [24,3], [4,5]],
>         args -> CallFuncList(CheckFindStdGens_SU, args));
[ true, true, true, true, true, true, true, true, true, true, true, true ]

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
# fail, on which RECOG.FindStdGens_SU restarts GoingDown
gap> List([3], q -> RECOG.SU_FinalDescent([GeneratorsOfGroup(SU(6, q))[1]],
>                                         GF(q^2), 10));
[ fail ]

# Odd degree: SU(5,q) has no GoingDown, SU(7,q) one step to SU(6,q), and
# the GoingUp adds the generators x, y of odd degree.
gap> List([[5,3], [5,5], [5,9], [5,27], [7,3], [7,9], [9,5], [11,3],
>          [13,7], [21,3]],
>         args -> CallFuncList(CheckFindStdGens_SU, args));
[ true, true, true, true, true, true, true, true, true, true ]

# The SLPs are in the generators of <G> also when they carry words in
# other memory generators
gap> m := GeneratorsWithMemory(GeneratorsOfGroup(SU(7, 3)));;
gap> G := Group([m[1] * m[2], m[2]]);;
gap> res := RECOG.FindStdGens_SU(G);;
gap> List(ResultOfStraightLineProgram(res.slpstd,
>                                     StripMemory(GeneratorsOfGroup(G))),
>         x -> res.bas * x * res.basi)
>   = RECOG.ClassicalStandardGenerators("SU", 7, GF(9)).all;
true

# RECOG.Form_Rewrite must return an SLP in the standard generators for
# elements of the standard copy
gap> CheckForm_Rewrite := function(d, q)
>     local f, W, std, G, els;
>     f := GF(q^2);
>     W := RECOG.Form_RewriteSetup("SU", d, f);
>     std := RECOG.ClassicalStandardGenerators("SU", d, f);
>     G := Group(std.all);
>     els := Concatenation(List([1 .. 4], i -> PseudoRandom(G)), std.all,
>                          [One(G), std.delta^std.u, std.y^std.v]);
>     return ForAll(els, g -> ResultOfStraightLineProgram(
>                                 RECOG.Form_Rewrite(W, g), std.all) = g);
> end;;
gap> ForAll([4 .. 9], d -> ForAll([3, 5, 9],
>                                   q -> CheckForm_Rewrite(d, q)));
true

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> STOP_TEST("sun.tst");
