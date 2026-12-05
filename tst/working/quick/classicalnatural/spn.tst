gap> START_TEST("spn.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> Reset(GlobalMersenneTwister, 1);;
gap> Reset(GlobalRandomSource, 1);;

# RECOG.FindStdGens_Sp must express the standard generators of Sp(d,q)
# of RECOG.ClassicalStandardGenerators as straight line programs in the
# given generators, with respect to the basis it returns.
gap> CheckFindStdGens_Sp := function(d, p, ext)
>     local q, G, res, gens, std, i;
>     q := p^ext;
>     G := Sp(d, q)^PseudoRandom(GL(d, q));
>     res := RECOG.FindStdGens_Sp(G);
>     gens := ResultOfStraightLineProgram(res.slpstd, GeneratorsOfGroup(G));
>     std := RECOG.ClassicalStandardGenerators("Sp", d, GF(q)).all;
>     for i in [1..Length(std)] do
>         if gens[i]^res.basi <> std[i] then
>             return Concatenation("Sp(", String(d), ",", String(q),
>                                  "): generator ", String(i), " is wrong");
>         fi;
>     od;
>     return true;
> end;;
gap> List([[4,3,1], [4,5,1], [6,3,1], [6,7,1], [6,3,2], [8,3,1], [12,3,1],
>          [8,5,1], [10,7,1], [14,3,2], [12,11,1]],
>         args -> CallFuncList(CheckFindStdGens_Sp, args));
[ true, true, true, true, true, true, true, true, true, true, true ]

# For q even, d = 4 by RECOG.FindStdGensSp4Even, and the others through
# Omega^+(6,q)
gap> List([[4,2,1], [4,2,4], [6,2,2], [6,2,3], [8,2,1], [8,2,2], [10,2,1],
>          [10,2,2], [12,2,1], [14,2,3], [18,2,1], [20,2,2]],
>         args -> CallFuncList(CheckFindStdGens_Sp, args));
[ true, true, true, true, true, true, true, true, true, true, true, true ]

# The SLPs are in the generators of <G> also when they carry words in
# other memory generators
gap> m := GeneratorsWithMemory(GeneratorsOfGroup(Sp(10, 3)));;
gap> G := Group([m[1] * m[2], m[2]]);;
gap> res := RECOG.FindStdGens_Sp(G);;
gap> List(ResultOfStraightLineProgram(res.slpstd,
>                                     StripMemory(GeneratorsOfGroup(G))),
>         x -> res.bas * x * res.basi)
>   = RECOG.ClassicalStandardGenerators("Sp", 10, GF(3)).all;
true

# RECOG.Form_Rewrite must return an SLP in the standard generators for
# elements of the standard copy
gap> CheckForm_Rewrite := function(d, q)
>     local f, W, std, G, els;
>     f := GF(q);
>     W := RECOG.Form_RewriteSetup("Sp", d, f);
>     std := RECOG.ClassicalStandardGenerators("Sp", d, f);
>     G := Group(std.all);
>     els := Concatenation(List([1 .. 4], i -> PseudoRandom(G)), std.all,
>                          [One(G), std.s^std.v]);
>     return ForAll(els, g -> ResultOfStraightLineProgram(
>                                 RECOG.Form_Rewrite(W, g), std.all) = g);
> end;;
gap> ForAll([4, 6, 8, 10], d -> ForAll([3, 5, 9, 25, 2, 4, 8],
>                                     q -> CheckForm_Rewrite(d, q)));
true

# and for a dense matrix that SLP has at most two lines per entry, whatever q
gap> RewriteLines := function(d, q)
>     local f, std, G, g, slp;
>     f := GF(q);
>     std := RECOG.ClassicalStandardGenerators("Sp", d, f).all;
>     G := Group(std);
>     g := Product([1 .. 6], i -> PseudoRandom(G));
>     slp := RECOG.Form_Rewrite(RECOG.Form_RewriteSetup("Sp", d, f), g);
>     if ResultOfStraightLineProgram(slp, std) <> g then
>         return infinity;
>     fi;
>     return Length(LinesOfStraightLineProgram(slp));
> end;;
gap> ForAll([2, 3, 16, 251, 256], q -> RewriteLines(30, q) < 2 * 30^2);
true

# ClassicalNatural makes natural Sp(d,q) a PSp leaf, also with scalars on
# the generators, and maps a conformal symplectic group onto C2 above it
gap> Leaf := function(ri)
>     if not IsLeaf(ri) then
>         ri := ImageRecogNode(ri);
>     fi;
>     return ri!.fhmethsel.successMethod;
> end;;
gap> S := Sp(8, 3);;
gap> Leaf(RECOG.TestGroup(S^PseudoRandom(GL(8, 3)), false, Size(S)));
"ClassicalNatural"
gap> G := Group(List(GeneratorsOfGroup(Sp(6, 5)), x -> Z(5)^Random([0 .. 3]) * x));;
gap> Leaf(RECOG.TestGroup(G, true, Size(Sp(6, 5)) / 2));
"ClassicalNatural"
gap> F := InvariantBilinearForm(S).matrix;;
gap> simil := First(List(Tuples([1, -1] * Z(3)^0, 8), DiagonalMat),
>                   x -> x * F * TransposedMat(x) = -F);;
gap> Leaf(RECOG.TestGroup(Group(Concatenation(GeneratorsOfGroup(S), [simil])),
>                         false, 2 * Size(S)));
"ClassicalNatural"

# The same for q even
gap> S := Sp(8, 4);;
gap> Leaf(RECOG.TestGroup(S^PseudoRandom(GL(8, 4)), false, Size(S)));
"ClassicalNatural"
gap> G := Group(List(GeneratorsOfGroup(Sp(6, 4)), x -> Z(4)^Random([0 .. 2]) * x));;
gap> Leaf(RECOG.TestGroup(G, true, Size(Sp(6, 4))));
"ClassicalNatural"
gap> # the naming test says "unknown" for about 1 in 150 random states
gap> Reset(GlobalMersenneTwister, 1);; Reset(GlobalRandomSource, 1);;
gap> S := Sp(10, 2);;
gap> Leaf(RECOG.TestGroup(S^PseudoRandom(GL(10, 2)), false, Size(S)));
"ClassicalNatural"
gap> S := Sp(4, 16);;
gap> Leaf(RECOG.TestGroup(S^PseudoRandom(GL(4, 16)), false, Size(S)));
"ClassicalNatural"
gap> S := Sp(4, 8);;
gap> Leaf(RECOG.TestGroup(S^PseudoRandom(GL(4, 8)), false, Size(S)));
"ClassicalNatural"
gap> G := Group(List(GeneratorsOfGroup(Sp(4, 64)),
>                     x -> Z(64)^Random([0 .. 62]) * x));;
gap> Leaf(RECOG.TestGroup(G, true, Size(Sp(4, 64))));
"ClassicalNatural"

# The numbers of calls made by <find> on <G> of RECOG.ClassicalInvariantForm
# in the degree of G, each a MeatAxe run, and of
# RECOG.ClassicalInvariantFormKrylov
gap> NrInvariantFormCalls := function(find, G)
>     local orig, origKrylov, n;
>     orig := RECOG.ClassicalInvariantForm;
>     origKrylov := RECOG.ClassicalInvariantFormKrylov;
>     n := [0, 0];
>     RECOG.ClassicalInvariantForm := function(args...)
>         if NrRows(args[2][1]) = DimensionOfMatrixGroup(G) then
>             n[1] := n[1] + 1;
>         fi;
>         return CallFuncList(orig, args);
>     end;
>     RECOG.ClassicalInvariantFormKrylov := function(args...)
>         n[2] := n[2] + 1;
>         return CallFuncList(origKrylov, args);
>     end;
>     find(G);
>     RECOG.ClassicalInvariantForm := orig;
>     RECOG.ClassicalInvariantFormKrylov := origKrylov;
>     return n;
> end;;

# RECOG.FindStdGens_Sp computes no form of <G> for d > 8 or q odd: the
# GoingUp reads it off its Krylov basis, and for q even the final
# descent needs it only on the terminal space of GoingDown
gap> List([[10, 3], [10, 2], [6, 4]], c -> NrInvariantFormCalls(
>         RECOG.FindStdGens_Sp, Sp(c[1], c[2])^PseudoRandom(GL(c[1], c[2]))));
[ [ 0, 0 ], [ 0, 0 ], [ 1, 0 ] ]

# LeafData of the PSp leaf names PSp(d,q); RECOG.TestGroup checks it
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
gap> LeafDataOfClassicalNatural(Sp(8, 3), true, Size(Sp(8, 3)) / 2);
[ "PSp", "simple", "Sp", [ "S8(3)" ] ]
gap> LeafDataOfClassicalNatural(Sp(4, 11), false, Size(Sp(4, 11)));
[ "PSp", "simple", "Sp", [ "S4(11)" ] ]
gap> LeafDataOfClassicalNatural(
>        Group(Concatenation(GeneratorsOfGroup(Sp(8, 3)), [simil])), false,
>        2 * Size(Sp(8, 3)));
[ "PSp", "simple", "Sp", [ "S8(3)" ] ]

# RECOG.ClassicalInvariantFormKrylov, from a nondegenerate subspace W and
# a basis of its orthogonal complement, returns a multiple of the form of
# the MeatAxe, with its quadratic form if given the one on W; from a basis
# which does not span the complement, fail or such a multiple
gap> KrylovCheck := function(type, G)
>     local gens, f, F0, W, C, quad, IsMultiple, good, bad;
>     gens := GeneratorsOfGroup(G);
>     f := FieldOfMatrixGroup(G);
>     F0 := RECOG.ClassicalInvariantForm(type, gens, f);
>     repeat
>         W := List([1 .. 4], i -> Random(f^NrRows(F0.gram)));
>     until RankMat(RECOG.FormGram(F0, W)) = 4;
>     C := MutableCopyMat(NullspaceMat(F0.gram
>              * TransposedMat(RECOG.FormConjugate(F0, W))));
>     quad := fail;
>     if IsBound(F0.quad) then
>         quad := RECOG.FormRestriction(F0, W).quad;
>     fi;
>     IsMultiple := F -> F <> fail and
>         F.gram * F0.gram[1, PositionNonZero(F0.gram[1])]
>         = F0.gram * F.gram[1, PositionNonZero(F0.gram[1])] and
>         (quad = fail or F.quad * F0.gram[1, PositionNonZero(F0.gram[1])]
>                         = F0.quad * F.gram[1, PositionNonZero(F0.gram[1])]);
>     good := RECOG.ClassicalInvariantFormKrylov(type, gens, f,
>                 Concatenation(W, C), 4, RECOG.FormGram(F0, W), quad);
>     C[1] := C[1] + W[2];
>     bad := RECOG.ClassicalInvariantFormKrylov(type, gens, f,
>                Concatenation(W, C), 4, RECOG.FormGram(F0, W), quad);
>     return [IsMultiple(good), bad = fail or IsMultiple(bad)];
> end;;
gap> Reset(GlobalMersenneTwister, 1);; Reset(GlobalRandomSource, 1);;
gap> List([["Sp", Sp(20, 3)], ["Sp", Sp(20, 4)], ["SU", SU(11, 3)],
>          ["O-", Omega(-1, 20, 2)], ["O", Omega(0, 21, 5)]],
>         c -> KrylovCheck(c[1], c[2]^PseudoRandom(GL(
>                  DimensionOfMatrixGroup(c[2]), FieldOfMatrixGroup(c[2])))));
[ [ true, true ], [ true, true ], [ true, true ], [ true, true ], 
  [ true, true ] ]

# The same for even q
gap> LeafDataOfClassicalNatural(Sp(4, 4), true, Size(Sp(4, 4)));
[ "PSp", "simple", "Sp", [ "S4(4)" ] ]
gap> LeafDataOfClassicalNatural(Sp(10, 2), true, Size(Sp(10, 2)));
[ "PSp", "simple", "Sp", [ "S10(2)" ] ]

# For q even, too, the SLPs are in the generators of <G> when these carry
# words in other memory generators
gap> m := GeneratorsWithMemory(GeneratorsOfGroup(Sp(10, 2)));;
gap> G := Group([m[1] * m[2], m[2]]);;
gap> res := RECOG.FindStdGens_Sp(G);;
gap> List(ResultOfStraightLineProgram(res.slpstd,
>                                     StripMemory(GeneratorsOfGroup(G))),
>         x -> res.bas * x * res.basi)
>   = RECOG.ClassicalStandardGenerators("Sp", 10, GF(2)).all;
true

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("spn.tst");
