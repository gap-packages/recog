gap> START_TEST("on-small.tst");
gap> oldInfoOrb := InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0);

# RECOG.FindStdGens_Omega expresses the standard generators of Omega(d,q)
# of small degree in the given generators, relative to the basis it returns
gap> CheckFindStdGens := function(e, d, q)
>     local f, type, G, res, std;
>     f := GF(q);
>     type := RECOG.OrthogonalTypes[Position([1, -1, 0], e)];
>     G := Omega(e, d, q)^RandomInvertibleMat(d, f);
>     res := RECOG.FindStdGens_Omega(G);
>     std := RECOG.ClassicalStandardGenerators(type, d, f).all;
>     return res.type = type
>            and ResultOfStraightLineProgram(res.slpstd, GeneratorsOfGroup(G))
>                = List(std, x -> res.basi * x * res.bas);
> end;;

# ClassicalNatural makes the natural Omega(d,q) of small degree a leaf, for
# three seeds each, as a matrix group and as a projective group with
# scalars on the generators; RECOG.TestGroup checks the size and the SLPs
# of random elements. -1 lies in Omega^e(d,q) if and only if
# q^(d/2) = e mod 4.
gap> CheckLeaf := function(e, d, q)
>     local f, S, centre, seed, proj, G, size, ri;
>     f := GF(q);
>     S := Omega(e, d, q);
>     centre := 1;
>     if e <> 0 and IsOddInt(q) and (q^(d / 2) - e) mod 4 = 0 then
>         centre := 2;
>     fi;
>     for seed in [1 .. 3] do
>         for proj in [false, true] do
>             Reset(GlobalMersenneTwister, seed);
>             Reset(GlobalRandomSource, seed);
>             G := S^RandomInvertibleMat(d, f);
>             size := Size(S);
>             if proj then
>                 G := Group(List(GeneratorsOfGroup(G),
>                                 x -> Z(q)^Random(1, q - 1) * x));
>                 size := size / centre;
>             fi;
>             ri := RECOG.TestGroup(G, proj, size);
>             if not IsReady(ri) then
>                 return false;
>             fi;
>             if not proj then
>                 ri := ImageRecogNode(ri);
>             fi;
>             if not IsLeaf(ri)
>                or ri!.fhmethsel.successMethod <> "ClassicalNatural" then
>                 return false;
>             fi;
>         od;
>     od;
>     return true;
> end;;

# Omega(7,q), q odd, by the final descent to Omega^+(6,q) and GoingUp; it
# has more than 1000 points for every q
gap> ForAll([3, 5, 9, 31], q -> CheckFindStdGens(0, 7, q));
true
gap> ForAll([3, 13, 31], q -> CheckLeaf(0, 7, q));
true

# Unsupported input is rejected: degree below 7, and a descent from
# another degree
gap> RECOG.FindStdGens_Omega(Omega(1, 2, 7));
Error, RECOG.FindStdGens_Omega: the degree must be at least 7
gap> RECOG.Omega_FinalDescent([IdentityMat(6, GF(3))], GF(3), fail, 10);
Error, RECOG.Omega_FinalDescent: <gens> must be 7x7 or 8x8 matrices

#
gap> SetInfoLevel(InfoOrb, oldInfoOrb);
gap> STOP_TEST("on-small.tst");
