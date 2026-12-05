gap> START_TEST("ClassicalForms.tst");

# RECOG.ScalarMultipleFrobenius(F, M) returns the scalar by which M
# multiplies the hermitian form, also for M with nonzero traces
gap> g := SU(4,5);;
gap> ForAll(GeneratorsOfGroup(g), m -> ForAll([0..23], k ->
>      RECOG.ScalarMultipleFrobenius(GF(25), Z(25)^k * m) = [Z(25)^(6*k)]));
true

# hence the form of SU(4,5) is found with scalars on its generators
gap> Reset(GlobalRandomSource, 1);; Reset(GlobalMersenneTwister, 1);;
gap> h := Group(Z(25)^3 * g.1, Z(25)^7 * g.2);;
gap> fmodule := RECOG.FormCandidatesFrobenius(h);;
gap> Length(fmodule);
1
gap> module := GModuleByMats(GeneratorsOfGroup(h), GF(25));;
gap> RECOG.InvariantFormFrobenius(module, fmodule[1])[1];
"unitary"

# and RecogniseClassical names SU(6,5) with scalars on its generators
gap> g := SU(6,5);;
gap> ForAll([1..10], function(i)
>      Reset(GlobalRandomSource, i); Reset(GlobalMersenneTwister, i);
>      return RecogniseClassical(Group(Z(25)^3 * g.1, Z(25)^7 * g.2))
>             .isSUContained = true;
>    end);
true

#
gap> STOP_TEST("ClassicalForms.tst");
