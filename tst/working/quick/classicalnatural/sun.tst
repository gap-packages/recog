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
gap> Filtered([4, 8, 16, 32, 64, 256], q -> not CheckFindStdGensSU4(q));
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
gap> List([3, 4], q -> RECOG.SU_FinalDescent([GeneratorsOfGroup(SU(6, q))[1]],
>                                            GF(q^2), 10));
[ fail, fail ]

# Odd degree: SU(5,q) has no GoingDown, SU(7,q) one step to SU(6,q), and
# the GoingUp adds the generators x, y of odd degree.
gap> List([[5,3], [5,5], [5,9], [5,27], [7,3], [7,9], [9,5], [11,3],
>          [13,7], [21,3]],
>         args -> CallFuncList(CheckFindStdGens_SU, args));
[ true, true, true, true, true, true, true, true, true, true ]

# Even q0 > 2: the final descent and the base case need no involutions.
gap> List([[4,4], [5,4], [6,4], [7,4], [8,8], [9,8], [12,16], [13,4],
>          [6,64], [5,256]],
>         args -> CallFuncList(CheckFindStdGens_SU, args));
[ true, true, true, true, true, true, true, true, true, true ]

# q0 = 2: GoingDown stops in degree 10, the final descent goes to SU(6,2).
gap> List([[4,2], [5,2], [6,2], [7,2], [8,2], [9,2], [10,2], [11,2],
>          [12,2], [15,2]],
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
gap> ForAll([4 .. 9], d -> ForAll([2, 3, 4, 5, 8, 9, 16],
>                                   q -> CheckForm_Rewrite(d, q)));
true

# and for a dense matrix that SLP has at most two lines per entry, whatever q
gap> RewriteLines := function(d, q)
>     local f, std, G, g, slp;
>     f := GF(q^2);
>     std := RECOG.ClassicalStandardGenerators("SU", d, f).all;
>     G := Group(std);
>     g := Product([1 .. 6], i -> PseudoRandom(G));
>     slp := RECOG.Form_Rewrite(RECOG.Form_RewriteSetup("SU", d, f), g);
>     if ResultOfStraightLineProgram(slp, std) <> g then
>         return infinity;
>     fi;
>     return Length(LinesOfStraightLineProgram(slp));
> end;;
gap> ForAll([[30, 2], [30, 3], [30, 16], [31, 4], [31, 13]],
>           c -> RewriteLines(c[1], c[2]) < 2 * c[1]^2);
true

# ClassicalNatural makes natural SU(d,q) a PSU leaf, also with scalars of
# GU(d,q) on the generators, and its SLPs accept any scalar. Generators
# with other scalars are left out: with them, RecogniseClassical often
# misses the form, as ClassicalForms_ScalarMultipleFrobenius of Forms
# 1.3.0 returns a wrong scalar. GU(4,5) is no leaf: scalars cannot bring
# its determinants of order 6 to 1, so it maps onto C2 above a PSU leaf.
gap> Leaf := function(ri)
>     if not IsLeaf(ri) then
>         ri := ImageRecogNode(ri);
>     fi;
>     return ri;
> end;;
gap> IsScalarMultiple := function(x, y)
>     local pos;
>     pos := PositionNonZero(y[1]);
>     return x = x[1, pos] / y[1, pos] * y;
> end;;
gap> S := SU(6, 3)^PseudoRandom(GL(6, 9));;
gap> ri := Leaf(RECOG.TestGroup(S, false, Size(S)));;
gap> ri!.fhmethsel.successMethod;
"ClassicalNatural"
gap> ForAll([1 .. 5], function(i)
>     local x;
>     x := PseudoRandom(S);
>     return IsScalarMultiple(ResultOfStraightLineProgram(
>                SLPforElement(ri, Z(9)^i * x), NiceGens(ri)), x);
> end);
true
gap> S := SU(7, 3)^PseudoRandom(GL(7, 9));;
gap> ri := Leaf(RECOG.TestGroup(S, false, Size(S)));;
gap> ri!.fhmethsel.successMethod;
"ClassicalNatural"
gap> ForAll([1 .. 5], function(i)
>     local x;
>     x := PseudoRandom(S);
>     return IsScalarMultiple(ResultOfStraightLineProgram(
>                SLPforElement(ri, Z(9)^i * x), NiceGens(ri)), x);
> end);
true
gap> S := SU(6, 4)^PseudoRandom(GL(6, 16));;
gap> ri := Leaf(RECOG.TestGroup(S, false, Size(S)));;
gap> ri!.fhmethsel.successMethod;
"ClassicalNatural"
gap> ForAll([1 .. 5], function(i)
>     local x;
>     x := PseudoRandom(S);
>     return IsScalarMultiple(ResultOfStraightLineProgram(
>                SLPforElement(ri, Z(16)^i * x), NiceGens(ri)), x);
> end);
true
gap> S := SU(7, 2)^PseudoRandom(GL(7, 4));;
gap> ri := Leaf(RECOG.TestGroup(S, false, Size(S)));;
gap> ri!.fhmethsel.successMethod;
"ClassicalNatural"
gap> ForAll([1 .. 5], function(i)
>     local x;
>     x := PseudoRandom(S);
>     return IsScalarMultiple(ResultOfStraightLineProgram(
>                SLPforElement(ri, Z(4)^i * x), NiceGens(ri)), x);
> end);
true
gap> S := SU(12, 2)^PseudoRandom(GL(12, 4));;
gap> Leaf(RECOG.TestGroup(S, false, Size(S)))!.fhmethsel.successMethod;
"ClassicalNatural"
gap> Leaf(RECOG.TestGroup(SU(4, 2), false, Size(SU(4, 2))))!.fhmethsel.successMethod;
"StabilizerChainProj"
gap> G := Group(List(GeneratorsOfGroup(SU(5, 3)), x -> Z(9)^(2 * Random([0 .. 3])) * x));;
gap> Leaf(RECOG.TestGroup(G, true, Size(SU(5, 3))))!.fhmethsel.successMethod;
"ClassicalNatural"
gap> G := Group(List(GeneratorsOfGroup(SU(4, 5)), x -> Z(25)^(4 * Random([0 .. 5])) * x));;
gap> Leaf(RECOG.TestGroup(G, true, Size(SU(4, 5)) / 2))!.fhmethsel.successMethod;
"ClassicalNatural"
gap> Leaf(RECOG.TestGroup(GU(4, 5), false, Size(GU(4, 5))))!.fhmethsel.successMethod;
"ClassicalNatural"

# LeafData of the PSU leaf names PSU(d,q); RECOG.TestGroup checks it
# against the size
gap> LeafDataOfClassicalNatural := function(g, proj, size)
>     local ri, leaf, data;
>     repeat
>         ri := RECOG.TestGroup(g, proj, size);
>         leaf := First(RECOG.Leaves(ri),
>                       x -> fhmethsel(x).successMethod = "ClassicalNatural");
>     until leaf <> fail;
>     data := LeafData(leaf);
>     return [ leaf!.comment, data.type, data.nicegens,
>              List(data.factors, f -> f.name) ];
> end;;
gap> LeafDataOfClassicalNatural(SU(6, 3), true, Size(SU(6, 3)) / 2);
[ "PSU", "simple", "SU", [ "U6(3)" ] ]
gap> LeafDataOfClassicalNatural(SU(3, 5), true, Size(SU(3, 5)) / 3);
[ "PSU", "simple", "SU", [ "U3(5)" ] ]
gap> LeafDataOfClassicalNatural(GU(4, 5), false, Size(GU(4, 5)));
[ "PSU", "simple", "SU", [ "U4(5)" ] ]

# The same for even q0
gap> LeafDataOfClassicalNatural(SU(4, 4), true, Size(SU(4, 4)));
[ "PSU", "simple", "SU", [ "U4(4)" ] ]
gap> LeafDataOfClassicalNatural(SU(6, 2), true, Size(SU(6, 2)) / 3);
[ "PSU", "simple", "SU", [ "U6(2)" ] ]

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> STOP_TEST("sun.tst");
