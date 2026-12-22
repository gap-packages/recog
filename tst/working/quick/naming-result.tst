#
gap> START_TEST("naming-result.tst");

# RecogniseClassical returns these components and no others
gap> r := RecogniseClassical(SL(3, 5));;
gap> Set(RecNames(r)) = Set(["type", "isSLContained", "isSpContained",
>        "isSUContained", "isOmegaContained", "isReducible", "ClassicalForms",
>        "QuadraticForm", "QuadraticFormType", "d", "field"]);
true
gap> [r.type, r.d, r.field];
[ "linear", 3, GF(5) ]

# the type names the classical group that the group contains
gap> Type := G -> RecogniseClassical(G).type;;
gap> List([GL(4, 3), Sp(6, 3), SU(4, 3), GU(3, 5)], Type);
[ "linear", "symplectic", "unitary", "unitary" ]
gap> List([Omega(1, 6, 5), GO(1, 6, 4)], Type);
[ "orthogonalplus", "orthogonalplus" ]
gap> List([Omega(-1, 6, 5), GO(-1, 6, 4)], Type);
[ "orthogonalminus", "orthogonalminus" ]
gap> Type(Omega(0, 5, 5));
"orthogonalcircle"

# and is "unknown" for a group that contains none
gap> G := Group(List(GeneratorsOfGroup(SL(2, 5)), g -> DirectSumMat(g, g)));;
gap> r := RecogniseClassical(G);;
gap> [r.type, r.isReducible, r.isSLContained];
[ "unknown", true, false ]

# the working record of the algorithm holds more
gap> r := RECOG.ClassicalNamingState(SL(3, 5));;
gap> [r.isSLContained, r.isNotPSL, IsBound(r.module)];
[ true, true, true ]

#
gap> STOP_TEST("naming-result.tst");
