#
gap> START_TEST("naming-oplus4-subfield.tst");

# 7 divides 13^2-1, so it is no primitive prime divisor of 13^6-1
gap> IsPrimitivePrimeDivisor(13, 6, 7);
false
gap> IsPrimitivePrimeDivisor(13, 6, 157);
true

# Omega+(4,11) over GF(11^3): PSL(2,11) has elements of order 6 and 5,
# dividing q+1 = 2^2*3^2*37 and q-1, but 6 has no primitive prime divisor
# of 11^6-1, so the (q+1)-witnesses of [NP99, Theorem 5.3] are missing
gap> F := GF(11^3);;
gap> x := IdentityMat(4, F);; x[1, 2] := Z(11^3);;
gap> G := Group(List(GeneratorsOfGroup(Omega(1, 4, 11)), g -> g^x));;
gap> FieldOfMatrixGroup(G) = F;
true
gap> ForAny([1 .. 10], i -> RecogniseClassical(G).isOmegaContained = true);
false

# Omega+(4,11^3) is still named
gap> G := Group(List(GeneratorsOfGroup(Omega(1, 4, F)), g -> g^x));;
gap> ForAll([1 .. 5], i -> RecogniseClassical(G).isOmegaContained = true);
true

#
gap> STOP_TEST("naming-oplus4-subfield.tst");
