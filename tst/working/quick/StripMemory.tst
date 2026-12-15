#@local l, m
gap> START_TEST("StripMemory.tst");

# A matrix without memory is returned as it is, not copied row by row
gap> m := ImmutableMatrix(GF(7), IdentityMat(3, GF(7)));;
gap> IsIdenticalObj(RECOG.StripMemory(m), m);
true

# Objects with memory and lists of them lose their memory
gap> l := GeneratorsWithMemory([ m, 2 * m ]);;
gap> IsIdenticalObj(RECOG.StripMemory(l[1]), m);
true
gap> RECOG.StripMemory(l) = [ m, 2 * m ] and
>    not ForAny(RECOG.StripMemory(l), IsObjWithMemory);
true
gap> RECOG.StripMemory([ ]);
[  ]
gap> RECOG.StripMemory(5);
5

#
gap> STOP_TEST("StripMemory.tst");
