gap> START_TEST("su3.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> Reset(GlobalMersenneTwister, 1);;
gap> Reset(GlobalRandomSource, 1);;

# RECOG.FindStdGensSUBase must express the standard generators of SU(3,q)
# as straight line programs in the given generators, with respect to the
# basis it returns, which is a standard basis for a multiple of the form.
gap> CheckFindStdGensSU3 := function(q)
>     local F, G, res, gens, std, form;
>     F := GF(q^2);
>     G := SU(3, q)^PseudoRandom(GL(3, F));
>     res := RECOG.FindStdGensSUBase(GeneratorsOfGroup(G), F);
>     gens := ResultOfStraightLineProgram(res.slp, GeneratorsOfGroup(G));
>     std := RECOG.ClassicalStandardGenerators("SU", 3, F).all;
>     form := RECOG.ClassicalInvariantForm("SU", GeneratorsOfGroup(G), F);
>     form := RECOG.FormGram(form, res.bas);
>     return List(gens, g -> res.bas * g * res.bas^-1) = std
>            and form = form[1, 2] * RECOG.ClassicalStandardForm("SU", 3, F);
> end;;
gap> Filtered([3, 5, 7, 9, 11, 13, 25, 27, 49, 81, 243],
>             q -> not CheckFindStdGensSU3(q));
[  ]

# RECOG.FindStdGens_SU on SU(3,q)
gap> CheckFindStdGens_SU := function(q)
>     local F, G, res, gens;
>     F := GF(q^2);
>     G := SU(3, q)^PseudoRandom(GL(3, F));
>     res := RECOG.FindStdGens_SU(G);
>     gens := ResultOfStraightLineProgram(res.slpstd, GeneratorsOfGroup(G));
>     return List(gens, g -> g^res.basi)
>            = RECOG.ClassicalStandardGenerators("SU", 3, F).all;
> end;;
gap> ForAll([3, 5, 9, 27], CheckFindStdGens_SU);
true

# RECOG.Form_Rewrite must return an SLP in the standard generators for
# elements of the standard copy
gap> CheckForm_Rewrite := function(q)
>     local f, W, std, G, els;
>     f := GF(q^2);
>     W := RECOG.Form_RewriteSetup("SU", 3, f);
>     std := RECOG.ClassicalStandardGenerators("SU", 3, f);
>     G := Group(std.all);
>     els := Concatenation(List([1 .. 10], i -> PseudoRandom(G)), std.all,
>                          [One(G)]);
>     return ForAll(els, g -> ResultOfStraightLineProgram(
>                                 RECOG.Form_Rewrite(W, g), std.all) = g);
> end;;
gap> ForAll([3, 5, 7, 9, 25, 27], CheckForm_Rewrite);
true

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("su3.tst");
