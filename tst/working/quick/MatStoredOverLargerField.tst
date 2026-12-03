gap> START_TEST("MatStoredOverLargerField.tst");
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);

# Groups whose matrices are stored over a larger field than their entries
# generate, as ClassicalMaximals returns them for subfield subgroups.
gap> StoredOver := {G, f} -> GroupWithGenerators(
>      List(GeneratorsOfGroup(G), g -> ImmutableMatrix(f, g)));;
gap> RecogniseWithSeed := function(G, seed)
>   Reset(GlobalMersenneTwister, seed);
>   Reset(GlobalRandomSource, seed);
>   return RecogniseGroup(G);
> end;;

# a group of order 36 with entries in GF(2), stored over GF(4)
gap> a := [[0,1,1,0],[1,0,0,1],[0,0,0,1],[0,1,0,0]] * Z(2)^0;;
gap> b := [[0,0,0,1],[0,1,1,0],[0,0,1,0],[1,0,0,0]] * Z(2)^0;;
gap> G := StoredOver(Group(a, b), GF(4));;
gap> [FieldOfMatrixGroup(G), DefaultFieldOfMatrixGroup(G)];
[ GF(2), GF(2^2) ]
gap> ri := RecogniseWithSeed(G, 1);;
gap> IsReady(ri) and Size(ri) = 36;
true
gap> ri := RECOG.TestGroup(G, false, 36);;
gap> ri := RECOG.TestGroup(G, true, 36);;

# The root keeps the group it was given, and its nice generators are stored
# like the generators of that group. Matrices with different base domains need
# not be equal, so SLPs have to evaluate to the representation of the element
# they were asked for.
gap> ri := RecogniseWithSeed(G, 1);;
gap> IsIdenticalObj(Grp(ri), G);
true
gap> fhmethsel(ri).successMethod;
"StoredOverLargerField"
gap> DefaultFieldOfMatrixGroup(Grp(ImageRecogNode(ri)));
GF(2)
gap> x := PseudoRandom(G);;
gap> ResultOfStraightLineProgram(SLPforElement(ri, x), NiceGens(ri)) = x;
true

# an element with an entry outside the field of the group
gap> SLPforElement(ri, Z(4) * x);
fail
gap> ri := RecogniseProjectiveGroup(G);;
gap> slp := SLPforElement(ri, Z(4) * x);;
gap> IsEqualProjective(ResultOfStraightLineProgram(slp, NiceGens(ri)), x);
true
gap> y := List(x, ShallowCopy);; y[1,1] := y[1,1] + Z(4);;
gap> SLPforElement(ri, y);
fail

# Group() keeps generators with memory, and the field they are stored over,
# also when their entries lie in a subfield; genss builds the layers of a
# stabiliser chain this way. Else a projective chain of SU(4,2) gets a layer
# acting on vectors over GF(2), on which sifting an element over GF(4) fails.
gap> m := ImmutableMatrix(GF(4), [[0,1],[1,0]] * Z(2));;
gap> H := Group(GeneratorsOfGroup(GroupWithMemory([m])));;
gap> g := GeneratorsOfGroup(H)[1];;
gap> [IsObjWithMemory(g), StripMemory(g) = m, DefaultFieldOfMatrixGroup(H)];
[ true, true, GF(2^2) ]
gap> Reset(GlobalMersenneTwister, 4);;
gap> Reset(GlobalRandomSource, 4);;
gap> ri := RECOG.TestGroup(SU(4, 2), false, Size(SU(4, 2)));;

# Sp(4,2) stored over GF(8)
gap> G := StoredOver(Sp(4,2), GF(8));;
gap> ri := RecogniseWithSeed(G, 2);;
gap> IsReady(ri) and Size(ri) = 720;
true
gap> ri := RECOG.TestGroup(G, false, 720);;

# classical groups in their natural representation over a subfield
gap> G := StoredOver(SL(10,2), GF(4));;
gap> ri := RECOG.TestGroup(G, false, Size(SL(10,2)));;
gap> G := StoredOver(Sp(6,4), GF(16));;
gap> ri := RECOG.TestGroup(G, false, Size(Sp(6,4)));;
gap> G := StoredOver(SO(9,3), GF(9));;
gap> ri := RECOG.TestGroup(G, false, Size(SO(9,3)));;

# A group of order 576 in GL(4,4) with a diagonal block that generates
# GL(2,2), so that a node of its tree has entries in GF(2). GAP 4.13 and 4.14
# drop the memory of generators stored over a larger field when they form a
# group, and ClassicalNatural stopped with an error at that node.
gap> one := IdentityMat(4, GF(4));;
gap> Elementary := function(i, j)
>   local m;
>   m := NullMat(4, 4, GF(4));
>   m[i,j] := Z(2);
>   return m;
> end;;
gap> gens := [one, one + Elementary(2,3), PermutationMat((2,3), 4, GF(4)),
>             one + Elementary(4,1), one + Elementary(2,1) + Elementary(4,3),
>             DiagonalMat([Z(4), Z(4)^2, Z(4)^2, Z(4)])];;
gap> ForAll([1, 13], function(seed)
>   local ri;
>   ri := RecogniseWithSeed(GroupWithGenerators(gens), seed);
>   return IsReady(ri) and Size(ri) = 576;
> end);
true

# A node inside the tree can be stored over a larger field as well. In this
# dihedral group of order 30 the subgroup of order 3 has its entries in GF(4)
# and reaches a node with a hint; when the hint does not apply, no other
# method may see that node. List the methods, other than hints and
# TrivialGroup, that succeeded on generators not compressed over the field of
# their node.
gap> MixedStorageMethods := function(ri)
>   local res, stamp, G;
>   res := [];
>   G := Grp(ri);
>   stamp := fhmethsel(ri).successMethod;
>   if IsMatrixGroup(G) and Size(ri!.field) <= 256
>      and not ForAll(GeneratorsOfGroup(G),
>                     g -> RECOG.IsCompressedOverField(g, ri!.field))
>      and not stamp in ["StoredOverLargerField", "TrivialGroup"]
>      and not (IsBound(ri!.hints)
>               and ForAny(ri!.hints, h -> Stamp(h.method) = stamp)) then
>     Add(res, stamp);
>   fi;
>   if not IsLeaf(ri) then
>     Append(res, MixedStorageMethods(ImageRecogNode(ri)));
>     if KernelRecogNode(ri) <> fail then
>       Append(res, MixedStorageMethods(KernelRecogNode(ri)));
>     fi;
>   fi;
>   return res;
> end;;
gap> z := Z(16);;
gap> G := Group([[0*z, z^0], [z^0, 0*z]], [[z, 0*z], [0*z, z^-1]]);;
gap> ri := RecogniseWithSeed(G, 1);;
gap> IsReady(ri) and Size(ri) = 30;
true
gap> MixedStorageMethods(ri);
[  ]
gap> ri := RecogniseWithSeed(StoredOver(Sp(4,2), GF(8)), 2);;
gap> MixedStorageMethods(ri);
[  ]

# An element need not be stored like the generators of its group. A5 as
# permutation matrices over GF(2) is reducible, and the product of the base
# change matrix with a matrix in another representation is a plain list,
# which cannot be hashed.
gap> mats := List(GeneratorsOfGroup(AlternatingGroup(5)),
>                 p -> PermutationMat(p, 5, GF(2)));;
gap> Compressed := f -> (x -> ImmutableMatrix(f, x));;
gap> Plain := x -> List(x, ShallowCopy);;
gap> FindsSLP := function(storeGens, storeElement, projective)
>   local G, ri, x, slp;
>   G := Group(List(mats, storeGens));
>   Reset(GlobalMersenneTwister, 1);
>   Reset(GlobalRandomSource, 1);
>   if projective then
>     ri := RecogniseProjectiveGroup(G);
>   else
>     ri := RecogniseGroup(G);
>   fi;
>   x := PseudoRandom(G);
>   slp := SLPforElement(ri, storeElement(x));
>   return slp <> fail
>     and isequal(ri)(ResultOfStraightLineProgram(slp, NiceGens(ri)), x);
> end;;
gap> ForAll([false, true], projective ->
>      FindsSLP(Compressed(GF(2)), Compressed(GF(4)), projective)
>      and FindsSLP(Compressed(GF(2)), Plain, projective)
>      and FindsSLP(Plain, Compressed(GF(4)), projective)
>      and FindsSLP(Compressed(GF(4)), Compressed(GF(2)), projective)
>      and FindsSLP(Compressed(GF(4)), Plain, projective));
true

# nothing to do if the storage fits, or if there is no compressed
# representation
gap> TryMethod := G -> CallRecogMethod(
>      FindHomMethodsMatrix.StoredOverLargerField, RecogNode(G, false));;
gap> TryMethod(SL(3,4)) = NeverApplicable;
true
gap> G := Group(Z(257^2) * IdentityMat(2, GF(257)), IdentityMat(2, GF(257)));;
gap> TryMethod(G) = NeverApplicable;
true
gap> TryMethod(Group([[0,1],[-1,0]])) = NeverApplicable;
true
gap> TryMethod(StoredOver(SL(3,2), GF(4))) = Success;
true

#
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
gap> STOP_TEST("MatStoredOverLargerField.tst");
