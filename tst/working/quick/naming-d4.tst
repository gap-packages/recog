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

# q even, in a basis where the quadratic form is not diagonal
gap> ForAll([8, 16], q -> ForAll([1 .. 5], i -> RecogniseClassical(
>        Omega(1, 4, q)^RandomInvertibleMat(4, GF(q))).isOmegaContained
>        = true));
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

# Sp(4,q): the witnesses of RECOG.IsSp4NamingWitness have proportion
# at least 5/32 for q = 4 and q >= 7
gap> List([4, 7, 8, 9, 11, 13, 16, 17, 19, 32], q ->
>        RECOG.Degree4WitnessProportion("symplectic", q));
[ 17/90, 2/9, 4/21, 5/32, 6/25, 7/36, 1799/7650, 27/128, 20/81, 80/341 ]
gap> ForAll([4, 7, 8, 9, 11, 17, 19], q -> ForAll([1 .. 10], i ->
>        RecogniseClassical(Sp(4, q)).isSpContained = true));
true
gap> G := Group(Concatenation(GeneratorsOfGroup(Sp(4, 7)),
>                             [Z(7) * One(Sp(4, 7))]));;
gap> ForAll([1 .. 10], i -> RecogniseClassical(G).isSpContained = true);
true

# Sp(2,49):2 x Z written over GF(7) lies in CSp(4,7) and contains large basic
# ppd(4,7;4)-elements, but no witness: squares of its elements have no simple
# eigenvalue in GF(7)
gap> B := Basis(GF(49), [One(GF(49)), Z(49)]);;
gap> frob := List(BasisVectors(B), b -> Coefficients(B, b^7));;
gap> frob := BlockMatrix([[1, 1, frob], [2, 2, frob]], 2, 2) * One(GF(7));;
gap> H := Group(Concatenation(
>        List(GeneratorsOfGroup(SL(2, 49)), g -> BlownUpMat(B, g)),
>        [frob, Z(7) * One(frob)]));;
gap> ForAny([1 .. 200], function(i)
>        local g;
>        g := PseudoRandom(H);
>        return RECOG.IsSp4NamingWitness(g, CharacteristicPolynomial(g), GF(7));
>    end);
false
gap> ForAny([1 .. 10], i -> RecogniseClassical(H).isSpContained = true);
false

# Sz(8) x Z has large basic ppd(4,8;4)-elements of order 13, but no
# characteristic polynomial with an irreducible quadratic factor
gap> H := SuzukiGroup(IsMatrixGroup, 8);;
gap> H := Group(Concatenation(GeneratorsOfGroup(H), [Z(8) * One(H)]));;
gap> ForAny([1 .. 10], i -> RecogniseClassical(H).isSpContained = true);
false

# Omega^+(4,q) for q < 11, q <> 8 is named without Kronecker factor witnesses
gap> RECOG.Degree4WitnessProportion("orthogonalplus", 7);
0

#
gap> STOP_TEST("naming-d4.tst");
