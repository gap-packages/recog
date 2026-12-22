#
# Direct products of two classical groups in their natural representations,
# block diagonal. RECOG.TestGroup checks the size and SLPforElement on random
# elements; IsReady checks the whole tree.
#
# The families come from the test inputs of an old experiment on chief trees
# (misc/colva, deleted): SL, GL, Sp and SU, d <= 6, q <= 9.
#
gap> oldOrbInfoLevel := InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0); # genss may warn "Schreier tree is not shallow"
gap> TestDirectProducts := function(cases)
>   local c, F, g, ri;
>   for c in cases do
>     F := c[1];
>     g := DirectProduct(F(c[2], c[4]), F(c[3], c[4]));
>     ri := RECOG.TestGroup(g, false, Size(F(c[2], c[4])) * Size(F(c[3], c[4])));
>     if not IsReady(ri) then
>       Print("not ready: ", c, "\n");
>     fi;
>   od;
> end;;

#@if not IsBound(RECOG_TEST_SUITE) or RECOG_TEST_SUITE = "quick"
gap> TestDirectProducts(Concatenation(
>   List([2, 3, 4, 5, 7, 8, 9], q -> [SL, 2, 3, q]),
>   [ [SL, 4, 6, 2], [SL, 4, 6, 3] ],
>   List([2, 4, 7, 9], q -> [GL, 3, 4, q]),
>   [ [GL, 2, 6, 5] ],
>   List([2, 3, 5, 8], q -> [Sp, 2, 4, q]),
>   [ [Sp, 4, 4, 4] ],
>   List([2, 3, 4, 5], q -> [SU, 2, 2, q]),
>   [ [SU, 2, 3, 2], [SU, 3, 3, 3], [SU, 2, 4, 4] ]));
#@fi

#@if not IsBound(RECOG_TEST_SUITE) or RECOG_TEST_SUITE = "slow"
gap> TestDirectProducts(Concatenation(
>   List([2, 3, 4, 5, 7, 8, 9], q -> [SL, 4, 5, q]),
>   List([2, 3, 4, 5, 7, 8, 9], q -> [SL, 6, 6, q]),
>   List([2, 3, 4, 5, 7, 8, 9], q -> [GL, 2, 6, q]),
>   List([2, 3, 4, 5, 7, 8, 9], q -> [GL, 5, 6, q]),
>   List([2, 3, 4, 5, 7], q -> [Sp, 4, 6, q]),
>   [ [Sp, 6, 6, 4], [Sp, 2, 6, 5] ],
>   List([2, 3, 4], q -> [SU, 3, 5, q]),
>   [ [SU, 4, 4, 3], [SU, 5, 5, 2], [SU, 2, 6, 2] ]));
#@fi
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
