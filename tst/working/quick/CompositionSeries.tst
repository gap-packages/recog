#
# CompositionSeriesOfRecogNode, Height, LeafImage, Lift
#
gap> ReadPackage("recog","tst/products.g");;
gap> oldOrbInfoLevel := InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0); # genss may warn "Schreier tree is not shallow"

# RECOG.TestGroup runs RECOG.CheckCompositionSeries, which checks the factor
# orders against the size, the blocks of the nice generators, the heights
# of the generators of the factors, and Height, LeafImage and Lift on
# random elements. The order of the factors depends on the tree.
gap> check := function(g, projective, size)
>   local ri, ser, res;
>   ri := RECOG.TestGroup(g, projective, size);
>   ser := CompositionSeriesOfRecogNode(ri);
>   if ser.factors <> CompositionFactorsOfRecogNode(ri) then
>     return "factors differ from CompositionFactorsOfRecogNode";
>   elif Product(ser.factors, f -> f.order) <> size then
>     return "wrong order";
>   fi;
>   res := RECOG.CheckCompositionSeries(ri, 20);
>   if res <> true then
>     return res;
>   fi;
>   return SortedList(List(ser.factors, f -> f.name));
> end;;

#
# permutation groups
#
gap> check(Group(()), false, 1);
[  ]
gap> check(SymmetricGroup(4), false, 24);
[ "C2", "C2", "C2", "C3" ]
gap> check(WreathProduct(SymmetricGroup(4), SymmetricGroup(3)), false, 24^3*6);
[ "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C3", "C3", 
  "C3", "C3" ]
gap> check(PGL(2,7), false, 336);
[ "C2", "L2(7)" ]
gap> check(SymmetricGroup(11), false, Factorial(11));
[ "A11", "C2" ]
gap> check(AlternatingGroup(10), false, Factorial(10)/2);
[ "A10" ]
gap> check(DirectProduct(AlternatingGroup(5), SymmetricGroup(6)), false, 60*720);
[ "A5", "A6", "C2" ]
gap> check(Action(SymmetricGroup(9), Combinations([1..9], 2), OnSets), false,
>          Factorial(9));
[ "A9", "C2" ]

#
# matrix groups
#
gap> check(Group([[Z(64)]]), false, 63);
[ "C3", "C3", "C7" ]
gap> check(GL(2,3), false, 48);
[ "C2", "C2", "C2", "C2", "C3" ]
gap> check(GL(2,9), false, Size(GL(2,9)));
[ "A6", "C2", "C2", "C2", "C2" ]
gap> check(GL(4,3), false, Size(GL(4,3)));
[ "C2", "C2", "L4(3)" ]
gap> check(Sp(4,3), false, Size(Sp(4,3)));
[ "C2", "S4(3)" ]
gap> check(GU(3,3), false, Size(GU(3,3)));
[ "C2", "C2", "U3(3)" ]
gap> check(GL(6,5), false, Size(GL(6,5)));
[ "C2", "C2", "C2", "L6(5)" ]

# S_n in a representation that is not the natural one
gap> g := Group(List(GeneratorsOfGroup(SymmetricGroup(11)),
>                    x -> PermutationMat(x, 11, GF(7))));;
gap> check(g, false, Factorial(11));
[ "A11", "C2" ]

# a parabolic subgroup of GL(4,3): the kernel of the action on the
# diagonal blocks is a 3-group
gap> g := DirectProductOfMatrixGroup(GL(2,3), GL(2,3));;
gap> x := IdentityMat(4, GF(3));; x[3,1] := Z(3)^0;;
gap> g := Group(Concatenation(GeneratorsOfGroup(g), [ x ]));;
gap> check(g, false, 48^2 * 3^4);
[ "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C3", "C3", "C3", "C3", 
  "C3", "C3" ]

# direct products of two classical groups
gap> product := function(g, h)
>   return check(DirectProductOfMatrixGroup(g, h), false, Size(g) * Size(h));
> end;;
gap> product(SL(2,5), SL(3,5));
[ "A5", "C2", "L3(5)" ]
gap> product(GL(3,4), SL(2,4));
[ "A5", "C3", "C3", "L3(4)" ]
gap> product(Sp(4,3), SL(3,3));
[ "C2", "L3(3)", "S4(3)" ]
gap> product(SL(4,9), SL(2,9));
[ "A6", "C2", "C2", "C2", "L4(9)" ]
gap> product(SL(6,2), SL(2,2));
[ "C2", "C3", "L6(2)" ]

# other products
gap> check(WreathProduct(GL(2,3), SymmetricGroup(3)), false, 48^3 * 6);
[ "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", "C2", 
  "C2", "C3", "C3", "C3", "C3" ]
gap> check(TensorProductOfMatrixGroup(SL(2,5), SL(3,5)), false,
>          Size(SL(2,5)) * Size(SL(3,5)));
[ "A5", "C2", "L3(5)" ]

#
# projective groups: everything is modulo scalars
#
gap> check(GL(2,2), true, 6);
[ "C2", "C3" ]
gap> check(SL(2,3), true, 12);
[ "C2", "C2", "C3" ]
gap> check(GL(2,9), true, 720);
[ "A6", "C2" ]
gap> check(GL(4,3), true, Size(GL(4,3)) / 2);
[ "C2", "L4(3)" ]
gap> check(Sp(4,3), true, Size(Sp(4,3)) / 2);
[ "S4(3)" ]
gap> check(GL(6,5), true, Size(GL(6,5)) / 4);
[ "C2", "L6(5)" ]

# the scalars of GL(3,4) x GL(2,4) have order 3, and SL(5,7) x SL(6,7)
# has none
gap> g := DirectProductOfMatrixGroup(GL(3,4), GL(2,4));;
gap> check(g, true, Size(GL(3,4)) * Size(GL(2,4)) / 3);
[ "A5", "C3", "C3", "L3(4)" ]
gap> g := DirectProductOfMatrixGroup(SL(5,7), SL(6,7));;
gap> check(g, true, Size(SL(5,7)) * Size(SL(6,7)));
[ "C2", "C3", "L5(7)", "L6(7)" ]

#
# the generators of the factors 1 to k generate a group of the right order
#
gap> terms := function(g)
>   local ri, ser, gens, k;
>   ri := RECOG.TestGroup(g, false, Size(g));
>   ser := CompositionSeriesOfRecogNode(ri);
>   gens := [ One(g) ];
>   for k in [1..Length(ser.factors)] do
>     Append(gens, List(ser.gens[k],
>              s -> ResultOfStraightLineProgram(s, NiceGens(ri))));
>     if Size(Group(gens)) <> Product(ser.factors{[1..k]}, f -> f.order) then
>       return k;
>     fi;
>   od;
>   return true;
> end;;
gap> terms(SymmetricGroup(4));
true
gap> terms(WreathProduct(SymmetricGroup(4), SymmetricGroup(3)));
true
gap> terms(PGL(2,7));
true
gap> terms(SymmetricGroup(11));
true
gap> terms(SymmetricGroup(12));
true
gap> terms(DirectProduct(AlternatingGroup(5), SymmetricGroup(6)));
true
gap> terms(Action(SymmetricGroup(9), Combinations([1..9], 2), OnSets));
true
gap> terms(Group([[Z(64)]]));
true
gap> terms(GL(2,3));
true
gap> terms(GL(2,9));
true
gap> terms(GL(3,4));
true
gap> g := DirectProductOfMatrixGroup(GL(2,3), GL(2,3));;
gap> x := IdentityMat(4, GF(3));; x[3,1] := Z(3)^0;;
gap> terms(Group(Concatenation(GeneratorsOfGroup(g), [ x ])));
true

#
# the black-box leaf for a quotient of SL(d,q), with its centre
#
gap> leaf := RecogNode(SL(3,4), false);;
gap> repeat until SLCR.FindHom(leaf, SL(3,4), 3, 4) = Success;
gap> SetFilterObj(leaf, IsReady);
gap> RECOG.CheckCompositionSeries(leaf, 20);
true
gap> ser := CompositionSeriesOfRecogNode(leaf);;
gap> List(ser.factors, f -> f.name); ser.proven;
[ "C3", "L3(4)" ]
false

#
# the record, and the interface
#
gap> recognise := function(g)
>   local lvl, ri;
>   lvl := InfoLevel(InfoRecog);
>   SetInfoLevel(InfoRecog, 0);
>   ri := RecogniseGroup(g);
>   SetInfoLevel(InfoRecog, lvl);
>   return ri;
> end;;
gap> ri := recognise(GL(6,5));;
gap> ser := CompositionSeriesOfRecogNode(ri);;
gap> IsSubset(RecNames(ser),
>      [ "blocks", "factors", "gens", "index", "leaf", "leaves", "proven" ]);
true
gap> List(ser.factors, f -> f.name);
[ "C2", "C2", "L6(5)", "C2" ]
gap> ser.leaf; ser.index;
[ 1, 1, 2, 3 ]
[ 1, 2, 1, 1 ]
gap> ForAll(ser.leaves, IsLeaf);
true

# NiceGens of the root is the concatenation of the leaf blocks, image first
gap> ser.blocks;
[ [ 7 ], [ 3 .. 6 ], [ 1, 2 ] ]
gap> List(ser.leaves, l -> Length(NiceGens(l)));
[ 1, 4, 2 ]
gap> Concatenation(Reversed(ser.blocks)) = [1..Length(NiceGens(ri))];
true
gap> RECOG.CheckNiceGensBlocks(ri);
true

# the homomorphisms on the way to a leaf map its block onto its nice
# generators: the scalars are the kernel of the root, the top leaf is the
# image of its image
gap> x := List(NiceGens(ri){ser.blocks[1]},
>              x -> ImageElm(Homom(KernelRecogNode(ri)), x));;
gap> x = NiceGens(ser.leaves[1]);
true
gap> x := List(NiceGens(ri){ser.blocks[3]}, x -> ImageElm(Homom(ri), x));;
gap> x := List(x, y -> ImageElm(Homom(ImageRecogNode(ri)), y));;
gap> x = NiceGens(ser.leaves[3]);
true

# the generators of the factors; the first nice generator of the top leaf
# is trivial and is left out
gap> List(ser.gens, Length);
[ 1, 1, 4, 1 ]
gap> gens := List(ser.gens,
>       l -> List(l, s -> ResultOfStraightLineProgram(s, NiceGens(ri))));;
gap> List(gens, l -> List(l, x -> Height(ri, x)));
[ [ 1 ], [ 2 ], [ 3, 3, 3, 3 ], [ 4 ] ]
gap> gens[1][1] = -One(GL(6,5)); gens[2][1]^2 = gens[1][1];
true
true

# Height, LeafImage, Lift
gap> Height(ri, One(GL(6,5)));
0
gap> Height(ri, -One(GL(6,5)));
1
gap> LeafImage(ri, 1, -One(GL(6,5)));
1
gap> Lift(ri, 1, 1) = -One(GL(6,5));
true
gap> IsOne(Lift(ri, 1, 0)); IsOne(Lift(ri, 2, 2));
true
true
gap> x := Lift(ri, 2, 1);;
gap> Height(ri, x); LeafImage(ri, 2, x); LeafImage(ri, 2, x^3);
2
1
1
gap> x := DiagonalMat(Z(5)^0 * [ 2, 1, 1, 1, 1, 1 ]);;
gap> Height(ri, x); LeafImage(ri, 4, x);
4
1
gap> Height(ri, x / Lift(ri, 4, 1)) < 4;
true
gap> x := First(GeneratorsOfGroup(SL(6,5)), x -> not IsOne(x^2));;
gap> Height(ri, x);
3
gap> y := Lift(ri, 3, LeafImage(ri, 3, x));;
gap> Height(ri, y); Height(ri, x / y) < 3;
3
true
gap> LeafImage(ri, 5, x);
Error, <k> must be at most the length of the series
gap> Lift(ri, 5, 1);
Error, <k> must be at most the length of the series
gap> Lift(ri, 1, x);
Error, <s> must be an integer, as factor <k> is cyclic

# an element outside the group
gap> Height(recognise(AlternatingGroup(4)), (1,2));
fail
gap> rj := recognise(Group((1,2), (3,4,5)));;
gap> Height(rj, (1,3)); LeafImage(rj, 1, (1,3)); LeafImage(rj, 2, (1,3));
fail
fail
fail
gap> rj := recognise(Group((1,2,3,4,5,6,7,8)));;
gap> Height(rj, (1,2)); LeafImage(rj, 1, (1,2));
fail
fail
gap> Height(recognise(GL(2,9)), Z(81) * IdentityMat(2, GF(81)));
fail

# proven: a snapshot, and no verification is triggered
gap> ser.proven; HasIsCorrect(ri);
false
false
gap> ri := recognise(GL(2,3));;
gap> IsCorrect(ri);
true
gap> CompositionSeriesOfRecogNode(ri).proven;
true
gap> CompositionSeriesOfRecogNode(recognise(SymmetricGroup(4))).proven;
true

# every node has a series
gap> ri := recognise(GL(4,3));;
gap> List(CompositionSeriesOfRecogNode(ImageRecogNode(ri)).factors, f -> f.name);
[ "L4(3)", "C2" ]
gap> List(CompositionSeriesOfRecogNode(KernelRecogNode(ri)).factors, f -> f.name);
[ "C2" ]

# a node that is not ready
gap> ri := RecogNode(SymmetricGroup(5), false, rec());;
gap> CompositionSeriesOfRecogNode(ri);
Error, the recognition described by this recognition node has failed!

#
# DisplayCompositionFactors for a matrix and a projective root
#
gap> DisplayCompositionFactors(recognise(GL(2,7)));
Group of size 2016
 | C2
Group of size 1008
 | L2(7)
Group of size 6
 | C3
Group of size 2
 | C2
1
gap> SetInfoLevel(InfoRecog, 0);
gap> DisplayCompositionFactors(RecogniseProjectiveGroup(GL(4,3)));
Group of size 12130560
 | C2
Group of size 6065280
 | L4(3)
1
gap> SetInfoLevel(InfoRecog, 1);
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
