#
gap> START_TEST("naming-d4.tst");

# Omega^+(4,q) = SL(2,q) o SL(2,q) for q = 11, 13: an element whose two
# Kronecker factors both have projective order 6 has probability 1/36
gap> ForAll([1 .. 20], i ->
>        RecogniseClassical(Omega(1, 4, 11)).isOmegaContained = true);
true
gap> ForAll([1 .. 20], i ->
>        RecogniseClassical(Omega(1, 4, 13)).isOmegaContained = true);
true

# q = 31: q+1 = 32 contains no primitive prime divisor of q^2-1
gap> ForAll([1 .. 20], i ->
>        RecogniseClassical(Omega(1, 4, 31)).isOmegaContained = true);
true

# SL(2,25) acting on the tensor product of the natural module and its Frobenius
# twist: a diagonal subgroup of Omega^+(4,25), with o1 = o2 for every element
gap> H := Group(List(GeneratorsOfGroup(SL(2, 25)),
>        g -> KroneckerProduct(g, List(g, r -> List(r, x -> x^5)))));;
gap> ForAny([1 .. 20], function(i)
>        local r;
>        r := RecogniseClassical(H);
>        return r.isOmegaContained = true and r.q = 25;
>    end);
false

# The second Sp(4,q) witness, q >= 4: an irreducible quadratic factor of the
# characteristic polynomial of g and a root of multiplicity 1 of that of g^2 in
# GF(q); for q = 5, order divisible by 15 and a root in GF(5)
gap> IsWitness := g -> RECOG.IsSp4NamingWitness(g, CharacteristicPolynomial(g),
>        FieldOfMatrixList([g]));;
gap> WithScalars := G -> Group(Concatenation(GeneratorsOfGroup(G),
>        [PrimitiveRoot(FieldOfMatrixGroup(G)) * One(G)]));;
gap> WitnessProportion := function(G)
>     local cc;
>     cc := ConjugacyClasses(G);
>     return Sum(Filtered(cc, c -> IsWitness(Representative(c))), Size) / Size(G);
> end;;
gap> List([2, 3, 4, 5, 7, 8, 9, 11, 13, 17, 19], q ->
>        RECOG.Degree4WitnessProportion("symplectic", q));
[ 0, 0, 2/15, 2/15, 1/8, 4/21, 1/10, 1/6, 1/7, 1/6, 1/5 ]
gap> List([4, 5], q -> WitnessProportion(Sp(4, q)));
[ 2/15, 2/15 ]

# Extension field subgroups Sp(2,q^2):2 and GU(2,q):2 of Sp(4,q), and
# Sz(8) < Sp(4,8), contain no witness, also with scalars
gap> ExtFieldSubgroup := function(H)
>     local q, B;
>     q := RootInt(Size(FieldOfMatrixGroup(H)), 2);
>     B := Basis(AsField(GF(q), GF(q^2)));
>     return Group(Concatenation(
>        List(GeneratorsOfGroup(H), m -> BlownUpMat(B, m)),
>        [KroneckerProduct(IdentityMat(2, GF(q)),
>                          List(B, b -> Coefficients(B, b^q)))]));
> end;;
gap> NoWitness := function(G)
>     local Z;
>     Z := Elements(Group(PrimitiveRoot(FieldOfMatrixGroup(G)) * One(G)));
>     return ForAll(ConjugacyClasses(G), c ->
>        ForAll(Z, z -> not IsWitness(z * Representative(c))));
> end;;
gap> ForAll([4, 5, 7, 9], q -> NoWitness(ExtFieldSubgroup(SL(2, q^2))) and
>        NoWitness(ExtFieldSubgroup(GU(2, q))));
true
gap> NoWitness(SuzukiGroup(IsMatrixGroup, 8));
true

# Hence none of them is named Sp(4,q). The witness of [NP99] for q = 2^s-1
# and 3*2^s-1, order divisible by 4 or 3, also occurs in Sp(2,q^2):2.
gap> ForAny([7, 11, 23, 31], q -> RecogniseClassical(WithScalars(
>        ExtFieldSubgroup(SL(2, q^2)))).isSpContained = true);
false
gap> ForAny([5, 7, 9], q -> RecogniseClassical(WithScalars(
>        ExtFieldSubgroup(GU(2, q)))).isSpContained = true);
false
gap> ForAny([SuzukiGroup(IsMatrixGroup, 8),
>            WithScalars(SuzukiGroup(IsMatrixGroup, 8))],
>        G -> RecogniseClassical(G).isSpContained = true);
false

# Sp(4,q) is named, also conjugated and with scalars
gap> ForAll([4, 5, 7, 8, 9, 11, 17, 19, 23, 31], function(q)
>     local G;
>     G := Sp(4, q);
>     return ForAll([G, WithScalars(G)^RandomInvertibleMat(4, GF(q))], H ->
>        ForAll([1 .. 3], i -> RecogniseClassical(H).isSpContained = true));
> end);
true

# Omega^+(4,q) for q < 11, q <> 8 is named without Kronecker factor witnesses
gap> RECOG.Degree4WitnessProportion("orthogonalplus", 7);
0

#
gap> STOP_TEST("naming-d4.tst");
