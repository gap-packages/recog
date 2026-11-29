gap> START_TEST("naming-sp-quadratic.tst");

# Omega^-(8,2) has elements of orders 5, 9 and 17, the witnesses that
# NonGenericSymplectic uses for Sp(8,2), but it preserves a quadratic form.
# NonGenericOrthogonalMinus names it first; without that method, it must not
# be named as Sp(8,2) either.
gap> pos := PositionProperty(ClassicalMethDb, m -> IsIdenticalObj(m.method,
>        FindHomMethodsClassical.NonGenericOrthogonalMinus));;
gap> meth := Remove(ClassicalMethDb, pos);;
gap> ForAll([Omega(-1, 8, 2), GO(-1, 8, 2)], G -> ForAll([1 .. 10], i ->
>        RecogniseClassical(G).isSpContained = false));
true
gap> Add(ClassicalMethDb, meth, pos);

#
gap> STOP_TEST("naming-sp-quadratic.tst");
