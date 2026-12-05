gap> START_TEST("OvergroupsEvenQ.tst");
gap> oldOrbInfoLevel := InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0);

# GO^+-(d,q) = SO^+-(d,q) for q even, in matrix and projective mode, the
# latter with scalars on the generators, i.e. inside CO = GO Z.
# ClassicalNatural splits off the Dickson invariant.
gap> Check := function(e, d, q)
>     local f, G, H;
>     Reset(GlobalMersenneTwister, 1);
>     Reset(GlobalRandomSource, 1);
>     f := GF(q);
>     G := GO(e, d, q)^PseudoRandom(GL(d, f));
>     H := Group(List(GeneratorsOfGroup(G),
>                     x -> PrimitiveRoot(f)^Random([0 .. q - 2]) * x));
>     return Size(RECOG.TestGroup(G, false, Size(G))) = Size(G)
>            and Size(RECOG.TestGroup(H, true, Size(G))) = Size(G);
> end;;
gap> Filtered([[-1, 4, 8], [1, 4, 16], [1, 6, 4], [-1, 6, 8], [1, 6, 32],
>              [-1, 6, 32], [1, 8, 4], [-1, 8, 8], [1, 8, 16], [-1, 8, 32],
>              [1, 10, 2], [-1, 10, 4], [1, 10, 32]],
>             c -> not CallFuncList(Check, c));
[  ]

#
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> STOP_TEST("OvergroupsEvenQ.tst");
