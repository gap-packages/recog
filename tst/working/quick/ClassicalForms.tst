gap> START_TEST("ClassicalForms.tst");

# RecogniseClassical names SU(6,5) with scalars on its generators
gap> g := SU(6,5);;
gap> ForAll([1..10], function(i)
>      Reset(GlobalRandomSource, i); Reset(GlobalMersenneTwister, i);
>      return RecogniseClassical(Group(Z(25)^3 * g.1, Z(25)^7 * g.2))
>             .isSUContained = true;
>    end);
true

#
gap> STOP_TEST("ClassicalForms.tst");
