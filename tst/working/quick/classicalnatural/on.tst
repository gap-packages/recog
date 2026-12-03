gap> START_TEST("on.tst");
gap> Reset(GlobalMersenneTwister, 1);;
gap> Reset(GlobalRandomSource, 1);;

# The standard generators of the orthogonal types preserve the standard
# form, have determinant 1 and generate Omega.
gap> CheckStdGens := function(type, d, q)
>     local f, std, form, e;
>     f := GF(q);
>     std := RECOG.ClassicalStandardGenerators(type, d, f).all;
>     form := RECOG.ClassicalForm(type, d, f);
>     e := Position(RECOG.OrthogonalTypes, type);
>     e := [1, -1, 0][e];
>     return ForAll(std, g -> RECOG.FormRestriction(form, g) = form
>                             and IsOne(DeterminantMat(g)))
>            and RECOG.FormOrthogonalType(form, IdentityMat(d, f)) = type
>            and Size(Group(std)) = Size(Omega(e, d, q));
> end;;
gap> ForAll([["O+", 4, 5], ["O+", 6, 3], ["O+", 8, 3], ["O-", 4, 5],
>            ["O-", 6, 3], ["O-", 8, 3], ["O-", 4, 9], ["O", 3, 7],
>            ["O", 5, 5], ["O", 7, 3], ["O", 5, 9]],
>           c -> CallFuncList(CheckStdGens, c));
true

# RECOG.ClassicalInvariantForm and RECOG.FormStandardBasis give a standard
# basis of a conjugate of Omega, from random spanning vectors; for odd
# degree the form must be the right multiple.
gap> CheckStdBasis := function(type, d, q)
>     local f, e, G, form, B;
>     f := GF(q);
>     e := Position(RECOG.OrthogonalTypes, type);
>     e := [1, -1, 0][e];
>     G := Omega(e, d, q)^RandomInvertibleMat(d, f);
>     form := RECOG.ClassicalInvariantForm(type, GeneratorsOfGroup(G), f);
>     B := RECOG.FormStandardBasis(form, RandomInvertibleMat(d, f));
>     return B <> fail
>            and RECOG.FormRestriction(form, B)
>                = RECOG.ClassicalForm(type, d, f)
>            and RECOG.FormOrthogonalType(form, IdentityMat(d, f)) = type;
> end;;
gap> ForAll([1 .. 4], i -> ForAll([["O+", 6, 3], ["O+", 10, 25], ["O-", 4, 3],
>            ["O-", 8, 5], ["O-", 12, 9], ["O", 3, 3], ["O", 7, 5],
>            ["O", 9, 27], ["O", 11, 7]],
>           c -> CallFuncList(CheckStdBasis, c)));
true

# A hyperbolic pair is found also if the first two vectors span an
# anisotropic plane; an anisotropic plane has none.
gap> f := GF(7);;
gap> form := RECOG.ClassicalForm("O-", 4, f);;
gap> pair := RECOG.FormHyperbolicPair(form, IdentityMat(4, f){[3, 4, 1, 2]});;
gap> RECOG.FormGram(form, pair) = [[0, 1], [1, 0]] * One(f);
true
gap> RECOG.FormHyperbolicPair(form, IdentityMat(4, f){[3, 4]});
fail
gap> form := RECOG.ClassicalForm("O", 5, f);;
gap> e := IdentityMat(5, f);;
gap> pair := RECOG.FormHyperbolicPair(form,
>                [e[5], e[3] + Z(7) * e[4], e[1] + e[2]]);;
gap> RECOG.FormGram(form, pair) = [[0, 1], [1, 0]] * One(f);
true

# Lambda^2 of RECOG.Omega_KleinStandardPreimages are the standard generators of
# Omega^+(6,q), relative to the basis b_ij of the exterior square, and
# RECOG.Omega_KleinPreimage inverts Lambda^2 up to sign.
gap> CheckKlein := function(q)
>     local f, K, std, A, M;
>     f := GF(q);
>     K := RECOG.Omega_KleinBasis(IdentityMat(6, f));
>     std := RECOG.ClassicalStandardGenerators("O+", 6, f).all;
>     A := RECOG.Omega_KleinStandardPreimages(f);
>     if List(A, x -> RECOG.Omega_Wedge2(x, f)) <> List(std, x -> K * x * K^-1)
>        or not ForAll(A, x -> IsOne(DeterminantMat(x))) then
>         return false;
>     fi;
>     return ForAll([1 .. 5], function(i)
>         M := PseudoRandom(SL(4, q));
>         return RECOG.Omega_KleinPreimage(RECOG.Omega_Wedge2(M, f), f)
>                in [M, -M];
>     end);
> end;;
gap> Filtered([3, 5, 7, 9, 25, 27], q -> not CheckKlein(q));
[  ]

# RECOG.FindStdGensOmega6 returns SLPs for the standard generators of
# Omega^+(6,q) relative to a standard basis of the given form, and
# RECOG.Omega_FinalDescent those of an Omega^+(6,q) in Omega^+-(8,q), whose
# basis starts with a standard basis of the restricted form, also for
# q = 3 mod 4, where no involution centraliser has the type it needs.
gap> CheckOmega6 := function(q)
>     local f, G, form, res, gens;
>     f := GF(q);
>     G := Omega(1, 6, q)^PseudoRandom(GL(6, f));
>     form := RECOG.ClassicalInvariantForm("O+", GeneratorsOfGroup(G), f);
>     res := RECOG.FindStdGensOmega6(GeneratorsOfGroup(G), form, f);
>     gens := ResultOfStraightLineProgram(res.slp, GeneratorsOfGroup(G));
>     return List(gens, g -> res.bas * g * res.bas^-1)
>            = RECOG.ClassicalStandardGenerators("O+", 6, f).all
>            and RECOG.FormRestriction(form, res.bas)
>                = RECOG.ClassicalForm("O+", 6, f);
> end;;
gap> Filtered([3, 5, 7, 9, 11, 25, 27, 81], q -> not CheckOmega6(q));
[  ]
gap> CheckFinalDescent := function(e, q)
>     local f, G, form, res, gens, std;
>     f := GF(q);
>     G := Omega(e, 8, q)^PseudoRandom(GL(8, f));
>     form := RECOG.ClassicalInvariantForm("O+", GeneratorsOfGroup(G), f);
>     repeat
>         res := RECOG.Omega_FinalDescent(GeneratorsOfGroup(G), f, form,
>                                     RECOG.GoingDownRandomBound);
>     until res <> fail;
>     gens := ResultOfStraightLineProgram(res.slp, GeneratorsOfGroup(G));
>     std := RECOG.ClassicalStandardGenerators("O+", 6, f).all;
>     return List(gens, g -> res.bas * g * res.bas^-1)
>            = List(std, g -> DirectSumMat(g, IdentityMat(2, f)))
>            and RECOG.FormRestriction(form, res.bas{[1 .. 6]})
>                = RECOG.ClassicalForm("O+", 6, f);
> end;;
gap> Filtered([[1, 3], [-1, 3], [1, 5], [-1, 5], [1, 7], [-1, 7], [1, 9],
>              [-1, 11], [1, 27]], c -> not CallFuncList(CheckFinalDescent, c));
[  ]

# RECOG.FindStdGens_Omega must express the standard generators of Omega(d,q)
# of RECOG.ClassicalStandardGenerators as straight line programs in the
# given generators, with respect to the basis it returns.
gap> CheckFindStdGens_Omega := function(e, d, q)
>     local f, G, res, gens, std, i;
>     f := GF(q);
>     G := Omega(e, d, q)^PseudoRandom(GL(d, f));
>     res := RECOG.FindStdGens_Omega(G);
>     gens := ResultOfStraightLineProgram(res.slpstd, GeneratorsOfGroup(G));
>     std := RECOG.ClassicalStandardGenerators(res.type, d, f).all;
>     for i in [1 .. Length(std)] do
>         if gens[i]^res.basi <> std[i] then
>             return Concatenation(res.type, "(", String(d), ",", String(q),
>                                  "): generator ", String(i), " is wrong");
>         fi;
>     od;
>     return res.type = RECOG.OrthogonalTypes[Position([1, -1, 0], e)];
> end;;
gap> List([[1, 8, 3], [-1, 8, 3], [1, 8, 5], [1, 8, 7], [-1, 8, 9],
>          [0, 9, 3], [0, 9, 5], [1, 10, 5], [-1, 10, 7], [0, 11, 9],
>          [1, 12, 3], [-1, 14, 3], [0, 13, 7], [1, 20, 11], [-1, 22, 5],
>          [0, 21, 27], [0, 35, 3]],
>         args -> CallFuncList(CheckFindStdGens_Omega, args));
[ true, true, true, true, true, true, true, true, true, true, true, true, 
  true, true, true, true, true ]

# RECOG.Form_Rewrite must return an SLP in the standard generators for
# elements of the standard copy
gap> CheckForm_Rewrite := function(type, d, q)
>     local f, W, std, G, els;
>     f := GF(q);
>     W := RECOG.Form_RewriteSetup(type, d, f);
>     std := RECOG.ClassicalStandardGenerators(type, d, f);
>     G := Group(std.all);
>     els := Concatenation(List([1 .. 4], i -> PseudoRandom(G)), std.all,
>                          [One(G), std.s^std.v, std.delta^std.all[4]]);
>     return ForAll(els, g -> ResultOfStraightLineProgram(
>                                 RECOG.Form_Rewrite(W, g), std.all) = g);
> end;;
gap> ForAll([["O+", 8, 3], ["O+", 10, 5], ["O+", 8, 9], ["O-", 8, 3],
>            ["O-", 10, 5], ["O-", 8, 9], ["O", 9, 3], ["O", 11, 5],
>            ["O", 9, 9]],
>           c -> CallFuncList(CheckForm_Rewrite, c));
true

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

# RECOG.FindStdGens_Omega computes the form of <G> once, from the descent
# for d > 8
gap> List([[1, 10, 3], [0, 9, 3], [1, 8, 3]],
>         c -> NrInvariantFormCalls(RECOG.FindStdGens_Omega,
>                  Omega(c[1], c[2], c[3])^PseudoRandom(GL(c[2], c[3]))));
[ [ 0, 1 ], [ 0, 1 ], [ 1, 0 ] ]

# The SLPs are in the generators of <G> also when they carry words in
# other memory generators
gap> m := GeneratorsWithMemory(GeneratorsOfGroup(Omega(1, 10, 3)));;
gap> G := Group([m[1] * m[2], m[2]]);;
gap> res := RECOG.FindStdGens_Omega(G);;
gap> List(ResultOfStraightLineProgram(res.slpstd,
>                                     StripMemory(GeneratorsOfGroup(G))),
>         x -> res.bas * x * res.basi)
>   = RECOG.ClassicalStandardGenerators("O+", 10, GF(3)).all;
true

#
gap> STOP_TEST("on.tst");
