gap> START_TEST("sp4.tst");
gap> oldInfoLevel := InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0); # the stabiliser chain reports orbit sizes
gap> Reset(GlobalMersenneTwister, 1);;
gap> Reset(GlobalRandomSource, 1);;

# RECOG.Sp_FinalDescent must express the standard generators of an Sp(4,q)
# in Sp(n,q) as straight line programs in the given generators. Relative to
# the basis it returns, they are those of RECOG.ClassicalStandardGenerators,
# extended by the identity, and its first four rows are a standard basis of
# a multiple of the form. Sp(n,3) is recognised by a stabiliser chain.
gap> CheckSp_FinalDescent := function(n, q)
>     local f, G, gens, res, std, form;
>     f := GF(q);
>     G := Sp(n, q)^PseudoRandom(GL(n, q));
>     gens := GeneratorsOfGroup(G);
>     repeat
>         res := RECOG.Sp_FinalDescent(gens, f, RECOG.GoingDownRandomBound);
>     until res <> fail;
>     std := List(RECOG.ClassicalStandardGenerators("Sp", 4, f).all,
>                 x -> DirectSumMat(x, IdentityMat(n - 4, f)));
>     form := MTX.InvariantBilinearForm(GModuleByMats(gens, f));
>     form := (res.bas * form * TransposedMat(res.bas)){[1..4]}{[1..4]};
>     return List(ResultOfStraightLineProgram(res.slp, gens),
>                 g -> res.bas * g * res.bas^-1) = std
>            and form = form[1, 2] * RECOG.ClassicalStandardForm("Sp", 4, f);
> end;;
gap> Filtered([3, 5, 7, 9, 11, 13, 25, 27, 49, 81, 125, 243],
>             q -> not CheckSp_FinalDescent(4, q));
[  ]
gap> Filtered([[6, 3], [6, 5], [6, 9], [8, 3], [8, 7], [8, 27]],
>             args -> not CallFuncList(CheckSp_FinalDescent, args));
[  ]

# A proper subgroup, here a cyclic one, makes it return fail, on which
# RECOG.FindStdGens_Sp restarts GoingDown
gap> List([3, 5], q -> RECOG.Sp_FinalDescent([GeneratorsOfGroup(Sp(8, q))[1]],
>                                            GF(q), 10));
[ fail, fail ]

# RECOG.FindStdGensSp4Even, for q even, with the same result; q = 2 by a
# stabiliser chain
gap> CheckSp4Even := function(q)
>     local f, G, gens, res, std;
>     f := GF(q);
>     G := Sp(4, q)^PseudoRandom(GL(4, q));
>     gens := GeneratorsOfGroup(G);
>     res := RECOG.FindStdGensSp4Even(gens, f);
>     std := RECOG.ClassicalStandardGenerators("Sp", 4, f).all;
>     return List(ResultOfStraightLineProgram(res.slp, gens),
>                 g -> res.bas * g * res.bas^-1) = std;
> end;;
gap> Filtered([2, 4, 4, 8, 8, 16, 16, 32, 64, 256, 1024],
>             q -> not CheckSp4Even(q));
[  ]

# Omega^+(4,q) = SL(2,q) x SL(2,q): RECOG.Sp4Even_TensorFactors inverts
# RECOG.Sp4Even_TensorImage, and fails outside Omega
gap> f := GF(16);;
gap> A := PseudoRandom(SL(2, 16));; B := PseudoRandom(SL(2, 16));;
gap> RECOG.Sp4Even_TensorFactors(RECOG.Sp4Even_TensorImage(A, B, f), f)
>    = [A, B];
true
gap> RECOG.Sp4Even_TensorFactors(PermutationMat((3, 4), 4, f), f);
fail
gap> RECOG.Sp4Even_TensorFactors(NullMat(4, 4, f), f);
fail
gap> RECOG.Sp4Even_TensorFactors(IdentityMat(4, f){[1, 2, 3, 1]}, f);
fail

# Invalid input
gap> RECOG.FindStdGensSp4Even(GeneratorsOfGroup(Sp(6, 4)), GF(4));
Error, RECOG.FindStdGensSp4Even: <gens> must be 4x4 matrices
gap> RECOG.FindStdGensSp4Even(GeneratorsOfGroup(Sp(4, 5)), GF(5));
Error, RECOG.FindStdGensSp4Even: <f> must have even order
gap> RECOG.FindStdGens_SpEven(GroupWithMemory(Sp(2, 4)));
Error, RECOG.FindStdGens_SpEven: needs d >= 4, and q > 2 for d = 6

#
gap> SetInfoLevel(InfoOrb, oldInfoLevel);
gap> STOP_TEST("sp4.tst");
