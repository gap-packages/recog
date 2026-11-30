#
gap> START_TEST("naming-su3-psl27.tst");

# PSL(2,7) < SU(3,17): as 17 = 3 mod 7, its elements of order 7 are basic
# lppd(3,17^2;3)-elements, and it has elements of order 4 dividing q-1.
# [NP99, Theorem 5.6] needs a basic lppd element of order > 7 mod scalars.
gap> F := GF(17^2);;
gap> rep := First(IrreducibleRepresentations(PSL(2, 7), F),
>                 r -> Length(Image(r).1) = 3);;
gap> G := Image(rep);;
gap> FieldOfMatrixGroup(G) = F;
true
gap> ForAny([1 .. 10], i -> RecogniseClassical(G).isSUContained = true);
false

# the same with scalars adjoined: the order of the witness must be
# taken modulo scalars
gap> G := Group(Concatenation(GeneratorsOfGroup(G), [Z(17^2) * One(G)]));;
gap> ForAny([1 .. 10], i -> RecogniseClassical(G).isSUContained = true);
false

# SU(3,q) is still named, also with scalars
gap> ForAll([7, 17], q0 -> ForAll([1 .. 3], i ->
>         RecogniseClassical(SU(3, q0)).isSUContained = true));
true
gap> G := Group(Concatenation(GeneratorsOfGroup(SU(3, 17)),
>                             [Z(17^2) * One(SU(3, 17))]));;
gap> ForAll([1 .. 3], i -> RecogniseClassical(G).isSUContained = true);
true

#
gap> STOP_TEST("naming-su3-psl27.tst");
