#
gap> START_TEST("NameClassical.tst");

# the obsolete name still works
gap> IsRecord(RecogniseClassical(SL(3,5)));
true

#
gap> STOP_TEST("NameClassical.tst");
