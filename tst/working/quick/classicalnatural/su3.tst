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
gap> Filtered([4, 8, 16, 32, 64, 256], q -> not CheckFindStdGensSU3(q));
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
gap> ForAll([3, 4, 5, 8, 9, 16, 27], CheckFindStdGens_SU);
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
gap> ForAll([3, 4, 5, 7, 8, 9, 16, 25, 27, 32], CheckForm_Rewrite);
true

# ClassicalNatural makes natural SU(3,q) a PSU leaf, also for small q,
# also with scalars of GU(3,q) on the generators, and its SLPs accept any
# scalar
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
gap> CheckLeaf := function(G, proj, size, q)
>     local ri;
>     ri := Leaf(RECOG.TestGroup(G, proj, size));
>     return ri!.fhmethsel.successMethod = "ClassicalNatural"
>            and ForAll([1 .. 5], function(i)
>                  local x;
>                  x := PseudoRandom(G);
>                  return IsScalarMultiple(ResultOfStraightLineProgram(
>                      SLPforElement(ri, Z(q^2)^i * x), NiceGens(ri)), x);
>                end);
> end;;
gap> ForAll([3, 4, 5, 7, 8, 9, 16],
>           q -> CheckLeaf(SU(3, q)^PseudoRandom(GL(3, q^2)), false,
>                          Size(SU(3, q)), q));
true
gap> G := Group(List(GeneratorsOfGroup(SU(3, 8)),
>                    x -> Z(64)^(7 * Random([0 .. 8])) * x));;
gap> CheckLeaf(G^PseudoRandom(GL(3, 64)), true, Size(SU(3, 8)) / 3, 8);
true

# GU(3,7) is a leaf: scalars bring its determinants to 1, as
# gcd(3, 7+1) = 1
gap> Leaf(RECOG.TestGroup(GU(3, 7), false, Size(GU(3, 7))))!.fhmethsel.successMethod;
"ClassicalNatural"

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("su3.tst");
