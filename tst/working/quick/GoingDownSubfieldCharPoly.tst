gap> START_TEST("GoingDownSubfieldCharPoly.tst");

# RECOG.SLn_godown returns [rr, n] with rr acting irreducibly over GF(q) on
# an n-space and trivially on a complement. Elements of SL(16,2) stored over
# GF(4) have characteristic polynomials over GF(2), where an irreducible
# quartic may split into two quadratics over GF(4).
gap> g := Group(List(GeneratorsOfGroup(SL(16, 2)),
>                    x -> ImmutableMatrix(GF(4), x)));;
gap> IsGoodOutput := function(out)
>   local degs;
>   degs := List(Factors(PolynomialRing(GF(4)),
>                        CharacteristicPolynomial(out[1])), Degree);
>   return Number(degs, d -> d > 1) = 1 and Maximum(degs) = out[2];
> end;;
gap> Reset(GlobalRandomSource, 1);; Reset(GlobalMersenneTwister, 1);;
gap> outs := List([1 .. 40], i -> RECOG.SLn_godown([g, 16, 4, g]));;
gap> outs := Filtered(outs, out -> out <> fail and not IsOne(out[1]));;
gap> Length(outs) > 10;
true
gap> ForAll(outs, IsGoodOutput);
true

#
gap> STOP_TEST("GoingDownSubfieldCharPoly.tst");
