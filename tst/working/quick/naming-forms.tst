#
gap> START_TEST("naming-forms.tst");

# H wr S_2 acting on V + V for a group H of 2x2 matrices. Its derived
# subgroup lies in the base group, which is reducible.
gap> Wreath := function(H)
>     local F, one, gens;
>     F := DefaultFieldOfMatrixGroup(H);
>     one := IdentityMat(2, F);
>     gens := List(GeneratorsOfGroup(H), h -> MatrixByBlockMatrix(
>                  BlockMatrix([[1, 1, h], [2, 2, one]], 2, 2)));
>     Add(gens, MatrixByBlockMatrix(BlockMatrix([[1, 2, one], [2, 1, one]], 2, 2)));
>     return Group(gens);
> end;;
gap> WithScalar := G -> Group(Concatenation(GeneratorsOfGroup(G),
>        [PrimitiveRoot(DefaultFieldOfMatrixGroup(G)) * One(G)]));;
gap> HasForm := function(G, type)
>     local r;
>     r := RecogniseClassical(G);
>     return ForAny(r.ClassicalForms, f -> not IsTrivialForm(f) and
>                   IsSesquilinearForm(f) and
>                   ((type = "S" and IsSymplecticForm(f)) or
>                    (type = "U" and IsHermitianForm(f))));
> end;;

# a form that the given generators preserve is found
gap> ForAll([Wreath(Sp(2, 9)), Wreath(Sp(2, 19))], G -> HasForm(G, "S"));
true
gap> ForAll([Wreath(GU(2, 3)), Wreath(GU(2, 5))], G -> HasForm(G, "U"));
true

# with a scalar among the generators no form is found, and the group is
# given up after few random elements
gap> ForAll([Wreath(Sp(2, 9)), Wreath(GU(2, 3))], function(G)
>     local r;
>     r := RecogniseClassical(WithScalar(G));
>     return IsEmpty(r.ClassicalForms) and r.n < 10;
> end);
true

#
gap> STOP_TEST("naming-forms.tst");
