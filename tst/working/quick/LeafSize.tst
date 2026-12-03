#@local m, oldInfoLevel, ri
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);;

# A leaf method must set the size; recog does not compute Size(Grp(ri))
gap> m := RecogMethod("NoSize", "a leaf method that does not set the size",
> function(ri)
>   SetFilterObj(ri, IsLeaf);
>   return Success;
> end);;
gap> ri := RecogniseGeneric(SymmetricGroup(4), [rec(method := m, rank := 1)],
>                           "", rec());;
gap> Size(ri);
Error, the leaf method NoSize did not set the size

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
