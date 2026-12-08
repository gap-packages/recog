#
gap> START_TEST("naming-quadratic-form.tst");

# The quadratic form and its type are recorded for every orthogonal group,
# also for q odd and d even
gap> FormType := function(G)
>     local r;
>     r := RecogniseClassical(G);
>     if not IsQuadraticForm(r.QuadraticForm) then
>         return fail;
>     fi;
>     return r.QuadraticFormType;
> end;;
gap> ForAll([3, 4, 5, 7, 9], q ->
>        FormType(Omega(1, 6, q)) = "orthogonalplus");
true
gap> ForAll([3, 4, 5, 7, 9], q ->
>        FormType(Omega(-1, 6, q)) = "orthogonalminus");
true
gap> ForAll([3, 5, 7, 9], q ->
>        FormType(Omega(0, 5, q)) = "orthogonalcircle");
true
gap> ForAll([4, 8], d -> FormType(GO(1, d, 5)) = "orthogonalplus");
true
gap> ForAll([4, 8], d -> FormType(GO(-1, d, 5)) = "orthogonalminus");
true

# and for no other group
gap> List([SL(4, 5), Sp(4, 5), Sp(4, 4), SU(4, 3)], FormType);
[ fail, fail, fail, fail ]

#
gap> STOP_TEST("naming-quadratic-form.tst");
