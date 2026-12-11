gap> g := Group(Z(5)^0 * [
>    [ [ 0, 1, 0, 0, 0 ],
>      [ 1, 0, 0, 0, 0 ],
>      [ 0, 0, 0, 1, 0 ],
>      [ 0, 0, 1, 0, 0 ],
>      [ 2, 3, 3, 2, 1 ] ],
>    [ [ 0, 0, 1, 0, 0 ],
>      [ 0, 4, 4, 0, 0 ],
>      [ 1, 2, 1, 0, 0 ],
>      [ 0, 0, 0, 0, 1 ],
>      [ 4, 4, 4, 4, 4 ] ],
> ]);;
gap> ri := RECOG.TestGroup(g, true, 660);;

# 2.A8 in degree 8 over GF(5). Its element orders suggest L4(2) = A8, so
# ThreeLargeElOrders tries the black-box recognition of SL(4,2). It works
# modulo scalars, see below; comparing matrices, it has to give up.
gap> oldInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> ResetRandom := function(n)
>   Reset(GlobalMersenneTwister, n);
>   Reset(GlobalRandomSource, n);
> end;;
gap> gens := AtlasGenerators([ "2.A8", [ "2A8G1-f5r8B0.m1",
>                               "2A8G1-f5r8B0.m2" ], 1, 5 ]).generators;;
gap> ForAll([1..20], function(seed)
>   ResetRandom(seed);
>   return SLCR.SLDataStructure(GroupWithMemory(Group(gens)), 2, 1, 4) = fail;
> end);
true
gap> ForAll([1..3], function(seed)
>   local ri;
>   ResetRandom(seed);
>   ri := RecogniseGroup(Group(gens));
>   return IsReady(ri) and Size(ri) = 40320;
> end);
true

# The leaf of the black-box recognition of SL(d,q) stores its size. Else Size
# falls back to GAP's methods for the matrix group, which take long for L3(7)
# in degree 10 over GF(7) and do not give the order of the projective group.
gap> BlackBoxSL := function(G, projective, d, q)
>   local ri;
>   ri := RecogNode(G, projective);
>   repeat
>   until SLCR.FindHom(ri, G, d, q) = Success;
>   return ri;
> end;;
gap> gens := AtlasGenerators([ "L3(7)", [ "L37G1-f7r10aB0.m1",
>                               "L37G1-f7r10aB0.m2" ], 1, 7 ]).generators;;
gap> ri := BlackBoxSL(Group(gens), true, 3, 7);;
gap> HasSize(ri);
true
gap> Size(ri);
1876896
gap> ri := RECOG.TestGroup(Group(gens), false, 1876896);;

# the centre of SL(3,4) has order 3 and consists of scalars
gap> ri := BlackBoxSL(SL(3,4), false, 3, 4);;
gap> HasSize(ri) and Size(ri) = Size(SL(3,4));
true
gap> ri := BlackBoxSL(SL(3,4), true, 3, 4);;
gap> HasSize(ri) and Size(ri) = Size(SL(3,4)) / 3;
true

# In a projective node the SLP of an element must not depend on the scalar:
# the node above finds its kernel, the scalars of the group, as quotients of
# random elements by the evaluated SLPs of their images.
gap> nice := NiceGens(ri);;
gap> ForAll([1..10], function(i)
>   local x;
>   x := PseudoRandom(SL(3,4));
>   return ResultOfStraightLineProgram(SLPforElement(ri, x), nice)
>     = ResultOfStraightLineProgram(SLPforElement(ri, Z(4) * x), nice);
> end);
true

# SL(2,13) on the homogeneous polynomials of degree 7 contains the scalar
# -1. ThreeLargeElOrders takes the group modulo scalars for L2(13).
gap> SymmetricPowerOfSL2 := function(k, q)
>   local power, image;
>   # coefficients of (a x + b y)^n
>   power := {a, b, n} -> List([0..n], i -> Binomial(n, i) * a^(n-i) * b^i);
>   # row i: the image of x^(k-i) y^i under x -> a x + b y, y -> c x + d y
>   image := m -> List([0..k], i -> ProductCoeffs(
>       power(m[1,1], m[1,2], k-i), power(m[2,1], m[2,2], i)));
>   return Group(List(GeneratorsOfGroup(SL(2, q)), image));
> end;;
gap> ForAll([1..5], function(seed)
>   local ri;
>   ResetRandom(seed);
>   ri := RecogniseGroup(SymmetricPowerOfSL2(7, 13));
>   return IsReady(ri) and Size(ri) = 2184;
> end);
true

# SLCR.SLDataStructure gives up if SLCR.SLConstructBasisQ does. No group is
# known on which that happens in dimension 4 or more, so force it.
gap> origConstructBasisQ := SLCR.SLConstructBasisQ;;
gap> SLCR.SLConstructBasisQ := function(data, Q, Qgamma, d, q)
>   if d = 4 then
>     return fail;
>   fi;
>   return origConstructBasisQ(data, Q, Qgamma, d, q);
> end;;
gap> ForAll([1..5], function(seed)
>   ResetRandom(seed);
>   return SLCR.SLDataStructure(GroupWithMemory(SL(4,3)), 3, 1, 4) = fail;
> end);
true
gap> SLCR.SLConstructBasisQ := origConstructBasisQ;;

# Sym^2 of Sp(4,5) in degree 10. Its element orders 30 and 20 name S4(5);
# without an element of order 30 findchar sees [20, 13], which also fits
# L4(3), and the black-box recognition of SL(4,3) takes long to fail. The
# sample must consist of random elements of the socle, not of its
# generators from FastNormalClosure, which are conjugates of few elements.
gap> SymmetricSquare := function(m)
>   local basis;
>   basis := Filtered(Cartesian([1..Length(m)], [1..Length(m)]),
>                     p -> p[1] <= p[2]);
>   return List(basis, p -> List(basis, function(b)
>     if b[1] = b[2] then
>       return m[p[1], b[1]] * m[p[2], b[1]];
>     fi;
>     return m[p[1], b[1]] * m[p[2], b[2]] + m[p[1], b[2]] * m[p[2], b[1]];
>   end));
> end;;
gap> G := Group(List(GeneratorsOfGroup(Sp(4,5)), SymmetricSquare));;
gap> misses := Number([1..100], function(seed)
>   local ri;
>   ResetRandom(seed);
>   ri := RecogNode(G, true);
>   CallRecogMethod(FindHomMethodsProjective.ComputeSimpleSocle, ri);
>   return RECOG.findchar(ri, ri!.simplesocle,
>                         RECOG.RandElFuncSimpleSocle) <> 5;
> end);;
gap> misses <= 2;
true

# 4_1.L3(4) in degree 8 over GF(5), see GitHub issue #683. ThreeLargeElOrders
# finds L3(4), in characteristic 2, so LieTypeNonConstr must not name the
# group in characteristic 5; it named it U3(5).
gap> G := Group(Z(5)^0 * [
> [ [3,3,0,3,3,2,4,0], [4,4,0,1,1,0,0,4], [1,2,4,4,0,1,0,0], [1,2,0,4,4,0,2,0],
>   [2,2,2,3,3,3,3,4], [1,3,0,3,4,4,3,2], [1,4,1,4,1,3,3,3], [1,1,2,3,3,1,1,0] ],
> [ [0,3,2,0,0,3,3,4], [2,0,0,0,0,2,0,0], [3,1,1,2,1,2,4,4], [0,3,1,1,4,3,1,0],
>   [0,1,4,4,1,3,4,3], [2,0,1,0,0,4,0,0], [1,2,4,4,4,4,4,0], [2,2,1,4,3,0,4,4] ]
> ]);;
gap> ForAll([1..5], function(seed)
>   local ri;
>   ResetRandom(seed);
>   ri := RecogNode(G, true);
>   CallRecogMethod(FindHomMethodsProjective.ComputeSimpleSocle, ri);
>   CallRecogMethod(FindHomMethodsProjective.ThreeLargeElOrders, ri);
>   return CallRecogMethod(FindHomMethodsProjective.LieTypeNonConstr, ri)
>          = NeverApplicable and not IsBound(ri!.lieType);
> end);
true
gap> ri := RECOG.TestGroup(G, true, 20160);;

# In a projective node the black-box recognition of SL(d,q) compares modulo
# scalars, so it covers 4_1.L3(4) and 2.A8 = 2.L4(2), which are no quotients
# of SL(3,4) and SL(4,2): in 4_1.L3(4), lifts of commuting involutions of
# L3(4) need not commute. Without the projective comparisons it must fail.
gap> ForAll([1..5], function(seed)
>   local ri;
>   ResetRandom(seed);
>   ri := RecogNode(G, true);
>   return SLCR.FindHom(ri, G, 3, 4) = Success and Size(ri) = 20160;
> end);
true
gap> ForAll([1..2], function(seed)
>   ResetRandom(seed);
>   return SLCR.FindHom(RecogNode(G, false), G, 3, 4) = TemporaryFailure;
> end);
true
gap> G := Group(AtlasGenerators([ "2.A8", [ "2A8G1-f5r8B0.m1",
>                                 "2A8G1-f5r8B0.m2" ], 1, 5 ]).generators);;
gap> ForAll([1..5], function(seed)
>   local ri;
>   ResetRandom(seed);
>   ri := RecogNode(G, true);
>   return SLCR.FindHom(ri, G, 4, 2) = Success and Size(ri) = 20160;
> end);
true

# 4_1.L3(4).2 in SU(8,79), the C9 maximal subgroup that ClassicalMaximals
# gives, see GitHub issue #683. SLCR.FindHomOuter splits off the outer
# automorphism in cross characteristic, too. Entries are logarithms to the
# base Z(79^2).
gap> G := Group(List([
> [ [2880,401,2762,312,1132,229,5685,2320],
>   [1969,5067,1853,1697,4433,3251,4960,6075],
>   [2805,2092,5391,3303,3474,4880,989,5611],
>   [4307,4148,480,265,1600,6126,767,2068],
>   [2432,2179,412,5200,2215,5097,3023,5928],
>   [6037,1527,1360,1348,480,1569,2867,6038],
>   [4932,2320,2073,3661,3212,3028,933,479],
>   [5520,2748,2683,4928,3293,3195,5791,2880] ],
> [ [3920,4274,4546,820,3816,843,1075,4326],
>   [5484,5238,4364,4482,5593,3495,91,1976],
>   [4904,1858,4346,4461,2091,2865,425,436],
>   [3454,3930,5099,1851,2520,2987,2822,2183],
>   [2520,2987,2885,5079,970,3911,1123,4950],
>   [1411,51,5447,1467,2275,2680,4671,5449],
>   [999,836,4524,2507,2938,2971,6012,620],
>   [4065,4744,3156,5573,5459,738,5208,1517] ],
> [ [3281,3232,2949,2453,2842,4100,405,470],
>   [2114,4813,1345,2145,2488,1459,390,1575],
>   [3140,4687,420,3425,4560,2310,3721,200],
>   [5061,2180,4127,885,5830,5340,3892,658],
>   [508,4157,1918,1830,2055,3035,1755,1127],
>   [1130,3266,3750,2542,2333,2760,955,2871],
>   [5271,470,2954,4703,4520,2893,367,268],
>   [230,5349,2690,3472,1239,5480,5546,4139] ]
> ], m -> List(m, r -> List(r, k -> Z(79^2)^k))));;
gap> ResetRandom(6);
gap> ri := RecogNode(G, true);;
gap> FindHomMethodsProjective.ComputeSimpleSocle(ri) = NeverApplicable;
true
gap> SLCR.FindHomOuter(ri, G, 3, 4) = Success;
true
gap> Size(Group(List(GeneratorsOfGroup(G), x -> ImageElm(Homom(ri), x))));
2
gap> ri := RECOG.TestGroup(G, true, 40320);;

# Its orbits are short, so recognition takes a stabiliser chain, unless the
# limit for them is lowered
gap> oldOuterOrbitLimit := SLCR.OuterOrbitLimit;;
gap> SLCR.OuterOrbitLimit := 1;;
gap> ri := RECOG.TestGroup(G, true, 40320);;
gap> SLCR.OuterOrbitLimit := oldOuterOrbitLimit;;
gap> [ri!.fhmethsel.successMethod, IsLeaf(ri)];
[ "ThreeLargeElOrders", false ]

# Simple groups of Lie type in two characteristics
gap> List([ ["l",2,4], ["l",2,7], ["l",2,9], ["l",2,8], ["2G2",3], ["u",4,2],
>           ["s",4,3], ["o",5,3], ["u",3,3], ["G2",2], ["l",3,4], ["F4",2] ],
>         RECOG.LieTypeCharacteristics);
[ [ 2, 5 ], [ 2, 7 ], [ 2, 3 ], [ 2, 3 ], [ 2, 3 ], [ 2, 3 ], [ 2, 3 ], 
  [ 2, 3 ], [ 2, 3 ], [ 2, 3 ], [ 2 ], [ 2 ] ]
gap> SetInfoLevel(InfoRecog, oldInfoLevel);
