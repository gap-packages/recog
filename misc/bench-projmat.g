#############################################################################
##
##  Microbenchmarks for projective matrices (issue #82).
##
##  Compares plain matrices tested with IsOneProjective, IsEqualProjective
##  and RECOG.ProjectiveOrder (or their versions for several blocks below),
##  as recog did before projective matrices, against IsProjectiveMatrix.
##
##  Usage, from the recog directory:
##    gap -K 8g -q -b -A --quitonbreak --packagedirs "$PWD" misc/bench-projmat.g
##  then call ProjMatBench.Case(q, d, nrblocks) for each case.
##
##  Each figure is nanoseconds per call: the minimum over 5 runs of a loop
##  sized to take about 50 ms.
##
#############################################################################

LoadPackage("recog");

ProjMatBench := rec();

ProjMatBench.RunNs := 5 * 10^7;

# Calls <f>(<s>, <i>) for i in [1..n], where <s> := <setup>(<n>) is computed
# before every timed loop.
ProjMatBench.Time := function(f, setup)
  local s, t, n, best, r, i;
  s := setup(1);
  t := NanosecondsSinceEpoch();
  f(s, 1);
  t := Maximum(NanosecondsSinceEpoch() - t, 1);
  n := Maximum(1, QuoInt(ProjMatBench.RunNs, t));
  best := infinity;
  for r in [ 1 .. 5 ] do
    s := setup(n);
    t := NanosecondsSinceEpoch();
    for i in [ 1 .. n ] do
      f(s, i);
    od;
    best := Minimum(best, NanosecondsSinceEpoch() - t);
  od;
  return QuoInt(best, n);
end;

ProjMatBench.NoSetup := n -> fail;

# Identity, equality and order of matrices modulo one scalar per diagonal
# block in <blocks>; entries outside them are ignored.
ProjMatBench.IsOneBlocks := function(blocks, x)
  return ForAll(blocks, b -> IsOneProjective(ExtractSubMatrix(x, b, b)));
end;

ProjMatBench.IsEqualBlocks := function(blocks, x, y)
  return ForAll(blocks, b -> IsEqualProjective(ExtractSubMatrix(x, b, b),
                                               ExtractSubMatrix(y, b, b)));
end;

ProjMatBench.OrderBlocks := function(blocks, x)
  return Lcm(List(blocks,
                  b -> RECOG.ProjectiveOrder(ExtractSubMatrix(x, b, b))));
end;

# Block diagonal invertible matrix with <nrblocks> equal blocks.
ProjMatBench.RandomMat := function(F, d, nrblocks)
  local k;
  k := d / nrblocks;
  return ImmutableMatrix(F, DirectSumMat(List([ 1 .. nrblocks ],
                                       i -> RandomInvertibleMat(k, F))));
end;

# A straight line program of <len> products on two generators.
ProjMatBench.RandomSLP := function(len)
  local prog, i;
  prog := List([ 1 .. len ], i -> [ Random([ 1 .. i + 1 ]), 1,
                                    Random([ 1 .. i + 1 ]), 1 ]);
  return StraightLineProgramNC(prog, 2);
end;

# How a variant turns a plain matrix into an element, copies an element
# without its stored properties, and tests identity, equality and order.
ProjMatBench.Variant := function(name, blocks)
  if name = "raw" then
    if Length(blocks) = 1 then
      return rec( wrap := IdFunc,
                  fresh := IdFunc,
                  isone := IsOneProjective,
                  equal := IsEqualProjective,
                  order := RECOG.ProjectiveOrder );
    fi;
    return rec( wrap := IdFunc,
                fresh := IdFunc,
                isone := x -> ProjMatBench.IsOneBlocks(blocks, x),
                equal := { x, y } -> ProjMatBench.IsEqualBlocks(blocks, x, y),
                order := x -> ProjMatBench.OrderBlocks(blocks, x) );
  fi;
  return rec( wrap := M -> ProjectiveMatrixNC(M, blocks),
              fresh := W -> Objectify(FamilyObj(W)!.type, [ W![1] ]),
              isone := IsOne,
              equal := \=,
              order := Order );
end;

# Times for one variant; <x>, <y> plain matrices.
ProjMatBench.Times := function(name, x, y, blocks, slp)
  local v, z, X, Y, Y2, I, res, F;
  v := ProjMatBench.Variant(name, blocks);
  F := DefaultFieldOfMatrix(x);
  z := PrimitiveRoot(F);
  X := v.wrap(x);
  Y := v.wrap(y);
  Y2 := v.wrap(z * x);                     # equal to X, other representative
  res := rec();
  res.wrap := ProjMatBench.Time({ s, i } -> v.wrap(x), ProjMatBench.NoSetup);
  res.product := ProjMatBench.Time({ s, i } -> X * Y, ProjMatBench.NoSetup);
  res.inverse := ProjMatBench.Time({ s, i } -> X ^ -1, ProjMatBench.NoSetup);
  res.power := ProjMatBench.Time({ s, i } -> X ^ 37, ProjMatBench.NoSetup);
  # IsOne is a property: a projective matrix stores it, so test fresh ones.
  I := v.wrap(z * One(x));
  res.isone := ProjMatBench.Time({ s, i } -> v.isone(s[i]),
                                 n -> List([ 1 .. n ], i -> v.fresh(I)));
  res.equal := ProjMatBench.Time({ s, i } -> v.equal(X, Y2),
                                 ProjMatBench.NoSetup);
  res.order := ProjMatBench.Time({ s, i } -> v.order(X), ProjMatBench.NoSetup);
  res.memproduct := ProjMatBench.Time({ s, i } -> s[1] * s[2],
                        n -> GeneratorsWithMemory([ X, Y ]));
  res.slp := ProjMatBench.Time(
                 { s, i } -> ResultOfStraightLineProgram(slp, [ X, Y ]),
                 ProjMatBench.NoSetup);
  res.prodrep := ProjMatBench.Time(function(s, i)
                                     local j;
                                     for j in [ 1 .. 100 ] do
                                       Next(s);
                                     od;
                                   end,
                                   function(n)
                                     Reset(GlobalMersenneTwister, 2);
                                     return ProductReplacer([ X, Y ]);
                                   end);
  return res;
end;

# One case: GF(<q>), dimension <d>, <nrblocks> equal blocks. Returns, for
# each operation, [ raw, projective ] in nanoseconds per call.
ProjMatBench.Case := function(q, d, nrblocks)
  local F, x, y, blocks, k, slp, names, all, res, op;
  Reset(GlobalMersenneTwister, 1);
  Reset(GlobalRandomSource, 1);
  F := GF(q);
  x := ProjMatBench.RandomMat(F, d, nrblocks);
  y := ProjMatBench.RandomMat(F, d, nrblocks);
  slp := ProjMatBench.RandomSLP(1000);
  k := d / nrblocks;
  # one list for all elements, as recog would wrap them
  blocks := Immutable(List([ 1 .. nrblocks ],
                           i -> [ (i - 1) * k + 1 .. i * k ]));
  names := [ "raw", "projective" ];
  all := List(names, name -> ProjMatBench.Times(name, x, y, blocks, slp));
  res := rec();
  for op in RecNames(all[1]) do
    res.(op) := List(all, r -> r.(op));
  od;
  return res;
end;
