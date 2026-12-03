gap> START_TEST("goingup.tst");
gap> Reset(GlobalMersenneTwister, 1);;
gap> Reset(GlobalRandomSource, 1);;

# The root elements of RECOG.SL_RootElements and RECOG.Sp_RootElements
# are the elementary matrices resp. the root elements they name.
gap> CheckSLRoots := function(n, q)
>     local f, Y, R, i, j, lambda, M;
>     f := GF(q);
>     Y := GeneratorsWithMemory(
>              RECOG.ClassicalStandardGenerators("SL", n, f).all);
>     R := RECOG.SL_RootElements(Y, n, f);
>     for i in [1 .. n] do
>         for j in Difference([1 .. n], [i]) do
>             lambda := Random(f);
>             M := MutableCopyMat(IdentityMat(n, f));
>             M[i, j] := lambda;
>             if StripMemory(RECOG.SL_ElementaryMatrix(R, i, j, lambda)) <> M
>                then
>                 return [i, j, lambda];
>             fi;
>         od;
>     od;
>     return true;
> end;;
gap> ForAll([[2, 3], [3, 4], [4, 9], [5, 2], [6, 25], [7, 27]],
>           c -> CheckSLRoots(c[1], c[2]) = true);
true
gap> FormRootMatrix := function(R, kind, j, lambda, n)
>     local M, c, eps;
>     M := MutableCopyMat(IdentityMat(n, R.f));
>     c := R.conj(lambda);
>     eps := R.eps;
>     if kind = "Lf" then
>         M[1, 2] := lambda;
>     elif kind = "Le" then
>         M[2, 1] := eps * lambda;
>     elif kind = "See" then
>         M[2, 2 * j - 1] := lambda;
>         M[2 * j, 1] := -eps * c;
>     elif kind = "Sff" then
>         M[1, 2 * j] := lambda;
>         M[2 * j - 1, 2] := -eps * c;
>     elif kind = "M1j" then
>         M[1, 2 * j - 1] := lambda;
>         M[2 * j, 2] := -c;
>     else
>         M[2 * j - 1, 1] := lambda;
>         M[2, 2 * j] := -c;
>     fi;
>     return M;
> end;;
gap> CheckFormRoots := function(type, n, q)
>     local f, Y, R, J, kind, j, lambda, M;
>     f := GF(q);
>     Y := GeneratorsWithMemory(
>              RECOG.ClassicalStandardGenerators(type, n, f).all);
>     R := RECOG.Sp_RootElements(Y, n, f);
>     J := RECOG.ClassicalStandardForm(type, n, f);
>     for kind in ["Lf", "Le", "See", "Sff", "M1j", "Mj1"] do
>         for j in [2 .. n / 2] do
>             lambda := Random(f);
>             M := FormRootMatrix(R, kind, j, lambda, n);
>             if M * J * TransposedMat(M) <> J
>                or StripMemory(RECOG.Form_RootElement(R, kind, j, lambda))
>                   <> M then
>                 return [kind, j, lambda];
>             fi;
>         od;
>     od;
>     return true;
> end;;
gap> ForAll([["Sp", 4, 3], ["Sp", 6, 5], ["Sp", 8, 9], ["Sp", 10, 27]],
>           c -> CallFuncList(CheckFormRoots, c) = true);
true

# RECOG.SL_GoingUp, started from the standard generators of an
# embedded SL(2,q), returns words for the standard generators of SL(d,q)
# relative to the basis it returns.
gap> CheckSLGoingUp := function(d, q)
>     local f, B, init, std, gens, G, res;
>     f := GF(q);
>     B := RandomInvertibleMat(d, f);
>     init := List(RECOG.ClassicalStandardGenerators("SL", 2, f).all,
>                  x -> B^-1 * RECOG.GoingUpEmbed(x, d, f) * B);
>     std := RECOG.ClassicalStandardGenerators("SL", d, f).all;
>     gens := Concatenation(init, List(std, x -> B^-1 * x * B));
>     G := GroupWithMemory(Group(gens));
>     res := RECOG.SL_GoingUp(G,
>                rec( slp := StraightLineProgram(
>                                [List([1 .. Length(init)], i -> [i, 1])],
>                                Length(gens)),
>                     bas := B, n := 2 ));
>     return List(ResultOfStraightLineProgram(res.slp, gens),
>                 x -> res.bas * x * res.bas^-1) = std;
> end;;
gap> ForAll([[3, 2], [3, 3], [3, 4], [4, 2], [4, 3], [4, 9], [5, 5], [6, 7],
>            [9, 2], [10, 2], [12, 3], [13, 4], [20, 5], [21, 8], [8, 25],
>            [9, 49], [7, 211], [6, 1024], [5, 65537]],
>           c -> CallFuncList(CheckSLGoingUp, c));
true

# also from g s and from the next random g, if e is not cyclic for the
# first n elements
gap> data := RECOG.SL_GoingUpData;;
gap> skip := 0;;
gap> RECOG.SL_GoingUpData := function(arg)
>     skip := skip - 1;
>     if skip >= 0 then
>         return fail;
>     fi;
>     return CallFuncList(data, arg);
> end;;
gap> ForAll([1 .. 4], function(n)
>     skip := n;
>     return CheckSLGoingUp(8, 5) and CheckSLGoingUp(9, 4);
> end);
true
gap> RECOG.SL_GoingUpData := data;;

#
gap> STOP_TEST("goingup.tst");
