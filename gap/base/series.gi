#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  Copyright of recog belongs to its developers whose names are too numerous
##  to list here. Please refer to the COPYRIGHT file for details.
##
##  SPDX-License-Identifier: GPL-3.0-or-later
##
##
##  A composition series of a recognised group as data, read off the
##  recognition tree: CompositionSeriesOfRecogNode, Height, LeafImage, Lift.
##
##  The series of a leaf is cut into sections, bottom first. A section is
##  a record with the component `first`, the index of its lowest factor,
##  and either
##    gens:     SLPs in the nice generators that generate a nonabelian
##              simple factor modulo the lower sections, or
##    order, primes, exponent, power:
##              a cyclic section of order `order`, the product of `primes`
##              (ascending, one factor each, bottom first); `exponent(x)`
##              is the exponent of x modulo the lower sections with
##              respect to a fixed generator z, and `power(m)` is an SLP
##              for z^m.
##  `locate(x)` returns [s, e]: the section s whose term contains x but
##  whose lower neighbour does not, and the exponent e if s is cyclic;
##  [0, 0] for the identity.
##
#############################################################################

# NiceGens(ri) without memory. StripMemory would turn a compressed matrix
# into a plain list.
RECOG.NiceGensWithoutMemory := function(ri)
  local gens;
  gens := NiceGens(ri);
  if ForAny(gens, IsObjWithMemory) then
      return StripMemory(gens);
  fi;
  return gens;
end;

# The cofactors c_t = order / (primes[1] * ... * primes[t]) of a cyclic
# section: z^c_t generates the term of factor t modulo that of factor t-1.
RECOG.CyclicSectionCofactors := function(sec)
  local c, cofactors, p;
  c := sec.order;
  cofactors := [];
  for p in sec.primes do
      c := c / p;
      Add(cofactors, c);
  od;
  return cofactors;
end;

# A cyclic section; see the top of this file.
RECOG.CyclicSection := function(order, exponent, power)
  local sec;
  sec := rec( order := order, primes := Factors(Integers, order),
              exponent := exponent, power := power );
  sec.cofactors := RECOG.CyclicSectionCofactors(sec);
  return sec;
end;

# The SLP in <n> generators returning generator <pos> to the power <m>.
RECOG.PowerSLP := function(pos, m, n)
  return StraightLineProgramNC([ [ pos, m ] ], n);
end;

# The SLPs returning those nice generators of the leaf <ri> that do not
# satisfy <islower>.
RECOG.NiceGensOutside := function(ri, islower)
  local n;
  n := Length(NiceGens(ri));
  return List(Filtered([1..n], i -> not islower(NiceGens(ri)[i])),
              i -> RECOG.PowerSLP(i, 1, n));
end;

# The exponent vector of <x> with respect to the pcgs among the nice
# generators of the soluble leaf <ri>, or fail.
RECOG.PcgsExponentsOfLeaf := function(ri, x)
  local data, exps, line, slp, i;
  data := LeafData(ri);
  if IsPermGroup(Grp(ri)) then
      if not x in Grp(ri) then
          return fail;
      fi;
      if not IsBound(ri!.pcgsOfNiceGens) then
          ri!.pcgsOfNiceGens := PcgsByPcSequenceNC(FamilyObj(x),
                                    NiceGens(ri){data.pcgs});
      fi;
      return ExponentsOfPcElement(ri!.pcgsOfNiceGens, x);
  fi;

  # The matrix leaves with a pcgs rewrite an element as one product of
  # powers of the nice generators, in ascending order.
  slp := SLPforElement(ri, x);
  if slp = fail then
      return fail;
  fi;
  line := LinesOfStraightLineProgram(slp);
  if Length(line) <> 1 or not ForAll(line[1], IsInt) then
      ErrorNoReturn("the SLP of the soluble leaf <ri> is not a single ",
                    "product of powers");
  fi;
  line := line[1];
  exps := ListWithIdenticalEntries(Length(NiceGens(ri)), 0);
  for i in [1, 3 .. Length(line) - 1] do
      if exps[line[i]] <> 0 or (i > 1 and line[i] <= line[i-2]) then
          ErrorNoReturn("the SLP of the soluble leaf <ri> is not a ",
                        "product in ascending order");
      fi;
      exps[line[i]] := line[i+1];
  od;
  exps := exps{data.pcgs};
  return List([1..Length(exps)], i -> exps[i] mod data.relativeOrders[i]);
end;

# Sections of a soluble leaf whose nice generators contain a pcgs.
RECOG.LeafSectionsPcgs := function(ri)
  local data, n, nr, section, sections;
  data := LeafData(ri);
  n := Length(NiceGens(ri));
  nr := Length(data.pcgs);

  # a function, so that each section keeps its own i
  section := i -> RECOG.CyclicSection(data.relativeOrders[i],
      function(x)
        local exps;
        exps := RECOG.PcgsExponentsOfLeaf(ri, x);
        if exps = fail then
            return fail;
        fi;
        return exps[i];
      end,
      m -> RECOG.PowerSLP(data.pcgs[i], m, n));

  # the last element of a pcgs generates the bottom of the series
  sections := List(Reversed([1..nr]), section);

  return rec( sections := sections,
      locate := function(x)
        local exps, i;
        exps := RECOG.PcgsExponentsOfLeaf(ri, x);
        if exps = fail then
            return fail;
        fi;
        i := PositionProperty(exps, e -> e <> 0);
        if i = fail then
            return [ 0, 0 ];
        fi;
        return [ nr + 1 - i, exps[i] ];
      end );
end;

# Sections of a leaf that is nonabelian simple.
RECOG.LeafSectionsSimple := function(ri)
  return rec(
      sections := [ rec( gens := RECOG.NiceGensOutside(ri, isone(ri)) ) ],
      locate := function(x)
        if isone(ri)(x) then
            return [ 0, 0 ];
        fi;
        return [ 1, 0 ];
      end );
end;

# Sections of a leaf representing S_n on the nice generators (1,2) and
# (1,...,n): A_n, then the sign.
RECOG.LeafSectionsSn := function(ri)
  local n, parity, signs, threeCycle, even;
  n := LeafData(ri).factors[1].parameter[1];
  signs := [ (1,2), (1,2)^(n-1) ];

  # the action need not be the natural one, so SignPerm is of no use
  parity := function(x)
    local slp;
    slp := SLPforElement(ri, x);
    if slp = fail then
        return fail;
    fi;
    if IsOne(ResultOfStraightLineProgram(slp, signs)) then
        return 0;
    fi;
    return 1;
  end;

  # (1,2)*(2,3), and the cycle among (1,...,n) and (2,...,n) that is even
  threeCycle := StraightLineProgramNC([ [ 1, 1, 2, -1, 1, 1, 2, 1 ] ], 2);
  if IsOddInt(n) then
      even := RECOG.PowerSLP(2, 1, 2);
  else
      even := StraightLineProgramNC([ [ 2, 1, 1, 1 ] ], 2);
  fi;

  return rec(
      sections := [ rec( gens := [ threeCycle, even ] ),
                    RECOG.CyclicSection(2, parity,
                                        m -> RECOG.PowerSLP(1, m, 2)) ],
      locate := function(x)
        local e;
        if isone(ri)(x) then
            return [ 0, 0 ];
        fi;
        e := parity(x);
        if e = fail then
            return fail;
        fi;
        return [ 1 + e, e ];
      end );
end;

# Sections of a leaf that is perfect with cyclic centre generated by <z>
# of order <c>, and simple modulo it.
RECOG.LeafSectionsQuasisimple := function(ri, z, c)
  local isCentral, exponent;

  isCentral := x -> ForAll(NiceGens(ri), g -> docommute(ri)(x, g));

  exponent := function(x)
    local y, e;
    y := One(z);
    for e in [0..c-1] do
        if isequal(ri)(x, y) then
            return e;
        fi;
        y := y * z;
    od;
    return fail;
  end;

  return rec(
      sections := [ RECOG.CyclicSection(c, exponent,
                                        m -> SLPforElement(ri, z^m)),
                    rec( gens := RECOG.NiceGensOutside(ri, isCentral) ) ],
      locate := function(x)
        local e;
        if not isCentral(x) then
            return [ 2, 0 ];
        fi;
        e := exponent(x);
        if e = fail then
            return fail;
        elif e = 0 then
            return [ 0, 0 ];
        fi;
        return [ 1, e ];
      end );
end;

# Sections of a leaf whose factors come from GAP's CompositionSeries of an
# isomorphic group: one section for each factor of that series.
RECOG.LeafSectionsSeriesRep := function(ri)
  local rep, gens, P, hom, toLeaf, series, sections, lower, upper, outside,
        u, i, cyclicSection;
  rep := RECOG.SeriesRepOfLeaf(ri);

  # Products of the nice generators along a stabiliser chain of the
  # image; for a projective leaf the result is a preimage up to scalars.
  gens := RECOG.NiceGensWithoutMemory(ri);
  if IsIdenticalObj(rep.image, IdFunc) then
      toLeaf := IdFunc;
  else
      P := Group(List(gens, rep.image));
      hom := GroupHomomorphismByImagesNC(P, Group(gens),
                                         GeneratorsOfGroup(P), gens);
      toLeaf := y -> ImagesRepresentative(hom, y);
  fi;

  cyclicSection := function(lower, u, p)
    local z;
    z := toLeaf(u);
    return RECOG.CyclicSection(p,
        function(x)
          local y, e;
          y := rep.image(x);
          if y = fail then
              return fail;
          fi;
          for e in [0..p-1] do
              if y in lower then
                  return e;
              fi;
              y := y / u;
          od;
          return fail;
        end,
        m -> SLPforElement(ri, z^m));
  end;

  # GAP's series descends
  series := Reversed(CompositionSeries(rep.group));
  sections := [];
  for i in [2..Length(series)] do
      lower := series[i-1];
      upper := series[i];
      outside := Filtered(GeneratorsOfGroup(upper), u -> not u in lower);
      if IsPrimeInt(Size(upper) / Size(lower)) then
          Add(sections, cyclicSection(lower, outside[1],
                                      Size(upper) / Size(lower)));
      else
          Add(sections, rec( gens := List(outside,
                                 u -> SLPforElement(ri, toLeaf(u))) ));
      fi;
  od;

  return rec( sections := sections,
      locate := function(x)
        local y, s, e;
        y := rep.image(x);
        if y = fail then
            return fail;
        fi;
        s := PositionProperty(series, U -> y in U);
        if s = fail then
            return fail;
        elif s = 1 then
            return [ 0, 0 ];
        fi;
        e := 0;
        if IsBound(sections[s-1].exponent) then
            e := sections[s-1].exponent(x);
        fi;
        return [ s - 1, e ];
      end );
end;

# The sections of the leaf <ri> and the function locating an element in
# them, see the top of this file.
RECOG.LeafSections := function(ri)
  local data, factors, ops, sec, first;
  factors := RECOG.LeafFactors(ri);
  data := LeafData(ri);

  if factors = [] then
      ops := rec( sections := [], locate := x -> [ 0, 0 ] );
  elif IsBound(data.pcgs) then
      ops := RECOG.LeafSectionsPcgs(ri);
  elif data.type = "simple" then
      ops := RECOG.LeafSectionsSimple(ri);
  elif data.type = "almostsimple" and IsBound(data.nicegens)
       and data.nicegens = "SnAn" then
      ops := RECOG.LeafSectionsSn(ri);
  elif data.type = "quasisimple" and IsBound(data.nicegens)
       and data.nicegens = "SLCR" then
      ops := RECOG.LeafSectionsQuasisimple(ri, ri!.data.centre,
                 Product(factors{[1..Length(factors)-1]}, f -> f.order));
  else
      ops := RECOG.LeafSectionsSeriesRep(ri);
  fi;

  first := 1;
  for sec in ops.sections do
      sec.first := first;
      if IsBound(sec.gens) then
          first := first + 1;
      else
          first := first + Length(sec.primes);
      fi;
  od;
  if first <> Length(factors) + 1 then
      ErrorNoReturn("the series of the leaf <ri> does not fit its ",
                    "composition factors");
  fi;
  return ops;
end;

# The section of the leaf series <ser> with factor <j>, and the position
# of <j> in it.
RECOG.SectionOfLeafFactor := function(ser, j)
  local sec;
  sec := First(Reversed(ser.leafops.sections), s -> s.first <= j);
  return [ sec, j - sec.first + 1 ];
end;

# The height of <x> in the series of the leaf <ri>, or fail.
RECOG.LeafHeight := function(ri, x)
  local ops, where, sec, t;
  ops := CompositionSeriesOfRecogNode(ri).leafops;
  where := ops.locate(x);
  if where = fail or where[1] = 0 then
      return where;
  fi;
  sec := ops.sections[where[1]];
  if IsBound(sec.gens) then
      return [ sec.first, 0 ];
  fi;
  # the highest factor in which the exponent does not vanish
  t := First(Reversed([1..Length(sec.primes)]),
             t -> QuoInt(where[2], sec.cofactors[t]) mod sec.primes[t] <> 0);
  return [ sec.first + t - 1, where[2] ];
end;

# The image of <x> in factor <j> of the leaf <ri>, for <x> in term <j>.
RECOG.LeafFactorImage := function(ri, j, x)
  local where, sec, t, e;
  where := RECOG.SectionOfLeafFactor(CompositionSeriesOfRecogNode(ri), j);
  sec := where[1];
  t := where[2];
  if IsBound(sec.gens) then
      return x;
  fi;
  e := sec.exponent(x);
  if e = fail then
      return fail;
  fi;
  return QuoInt(e, sec.cofactors[t]) mod sec.primes[t];
end;

# An SLP in the nice generators of the leaf <ri> for an element of term
# <j> with image <s> in factor <j>.
RECOG.LeafFactorLift := function(ri, j, s)
  local where, sec, t;
  where := RECOG.SectionOfLeafFactor(CompositionSeriesOfRecogNode(ri), j);
  sec := where[1];
  t := where[2];
  if IsBound(sec.gens) then
      return SLPforElement(ri, s);
  elif not IsInt(s) then
      ErrorNoReturn("<s> must be an integer, as factor <k> is cyclic");
  fi;
  return sec.power(sec.cofactors[t] * (s mod sec.primes[t]));
end;

RECOG.CompositionSeriesOfLeaf := function(ri)
  local ops, n, sec, gens;
  ops := RECOG.LeafSections(ri);
  n := Length(NiceGens(ri));
  gens := [];
  for sec in ops.sections do
      if IsBound(sec.gens) then
          Add(gens, sec.gens);
      else
          Append(gens, List(sec.cofactors, c -> [ sec.power(c) ]));
      fi;
  od;
  return rec( factors := RECOG.LeafFactors(ri),
              leaves := [ ri ],
              blocks := [ [1..n] ],
              leaf := ListWithIdenticalEntries(Length(gens), 1),
              index := [1..Length(gens)],
              gens := gens,
              proven := LeafData(ri).proven,
              leafops := ops );
end;

# The SLP in <n> generators that applies <slp> to those at <positions>.
RECOG.SLPOnBlock := function(slp, positions, n)
  local select;
  if positions = [1..n] then
      return slp;
  fi;
  select := StraightLineProgramNC([ List(positions, i -> [ i, 1 ]) ], n);
  return CompositionOfStraightLinePrograms(slp, select);
end;

InstallMethod( CompositionSeriesOfRecogNode, "for a ready recognition node",
  [ IsRecogNode and IsReady ],
  function(ri)
    local image, kernel, nrImage, nrKernel, n, ser, k, leaf, leafgens;
    if IsLeaf(ri) then
        return RECOG.CompositionSeriesOfLeaf(ri);
    fi;

    n := Length(NiceGens(ri));
    image := CompositionSeriesOfRecogNode(ImageRecogNode(ri));
    nrImage := Length(NiceGens(ImageRecogNode(ri)));
    nrKernel := 0;
    if HasKernelRecogNode(ri) and KernelRecogNode(ri) <> fail then
        kernel := CompositionSeriesOfRecogNode(KernelRecogNode(ri));
        nrKernel := Length(NiceGens(KernelRecogNode(ri)));
    else
        kernel := rec( factors := [], leaves := [], blocks := [],
                       leaf := [], index := [] );
    fi;
    if n <> nrImage + nrKernel then
        ErrorNoReturn("NiceGens(<ri>) is not made of the nice generators ",
                      "of the image and of the kernel");
    fi;

    # the nice generators of the image come first, the factors of the
    # kernel come first
    ser := rec(
        factors := Concatenation(kernel.factors, image.factors),
        leaves := Concatenation(kernel.leaves, image.leaves),
        blocks := Concatenation(
            List(kernel.blocks, b -> [b[1]+nrImage..Last(b)+nrImage]),
            image.blocks),
        leaf := Concatenation(kernel.leaf,
                              image.leaf + Length(kernel.leaves)),
        index := Concatenation(kernel.index, image.index),
        gens := [] );

    for k in [1..Length(ser.factors)] do
        leaf := ser.leaf[k];
        leafgens := CompositionSeriesOfRecogNode(ser.leaves[leaf]).gens;
        ser.gens[k] := List(leafgens[ser.index[k]],
            slp -> RECOG.SLPOnBlock(slp, ser.blocks[leaf], n));
    od;

    ser.proven := HasIsCorrect(ri) and IsCorrect(ri)
                  and ForAll(ser.leaves, l -> LeafData(l).proven);
    return ser;
  end );

InstallMethod( CompositionSeriesOfRecogNode,
  "for a failed recognition node", [ IsRecogNode ],
  function(ri)
    ErrorNoReturn("the recognition described by this recognition node has ",
                  "failed!");
  end );

# The number of composition factors of the kernel of the node <ri>.
RECOG.NrKernelFactors := function(ri)
  if not HasKernelRecogNode(ri) or KernelRecogNode(ri) = fail then
      return 0;
  fi;
  return Length(CompositionSeriesOfRecogNode(KernelRecogNode(ri)).factors);
end;

# Descend from <ri> to the leaf in whose factors the height of <g> lies.
# Returns [k, leaf, x] with k the height, x the image of g in the leaf;
# [0] for the identity; fail if g is seen not to lie in the group.
RECOG.HeightAndLeafElement := function(ri, g)
  local h, image, res;
  if IsLeaf(ri) then
      h := RECOG.LeafHeight(ri, g);
      if h = fail then
          return fail;
      elif h[1] = 0 then
          return [ 0 ];
      fi;
      return [ h[1], ri, g ];
  fi;

  if not ValidateHomomInput(ri, g) then
      return fail;
  fi;
  image := ImageElm(Homom(ri), g);
  if image = fail then
      return fail;
  fi;

  if not isone(ImageRecogNode(ri))(image) then
      res := RECOG.HeightAndLeafElement(ImageRecogNode(ri), image);
      if res = fail or res[1] = 0 then
          return fail;
      fi;
      res[1] := res[1] + RECOG.NrKernelFactors(ri);
      return res;
  elif HasKernelRecogNode(ri) and KernelRecogNode(ri) <> fail then
      return RECOG.HeightAndLeafElement(KernelRecogNode(ri), g);
  elif isone(ri)(g) then
      return [ 0 ];
  fi;
  return fail;
end;

InstallMethod( Height, "for a ready recognition node and an element",
  [ IsRecogNode and IsReady, IsMultiplicativeElementWithInverse ],
  function(ri, g)
    local res;
    res := RECOG.HeightAndLeafElement(ri, g);
    if res = fail then
        return fail;
    fi;
    return res[1];
  end );

InstallMethod( LeafImage,
  "for a ready recognition node, a positive integer and an element",
  [ IsRecogNode and IsReady, IsPosInt, IsMultiplicativeElementWithInverse ],
  function(ri, k, g)
    local nrKernel;
    if k > Length(CompositionSeriesOfRecogNode(ri).factors) then
        ErrorNoReturn("<k> must be at most the length of the series");
    fi;
    while not IsLeaf(ri) do
        nrKernel := RECOG.NrKernelFactors(ri);
        if k <= nrKernel then
            ri := KernelRecogNode(ri);
        else
            if not ValidateHomomInput(ri, g) then
                return fail;
            fi;
            g := ImageElm(Homom(ri), g);
            if g = fail then
                return fail;
            fi;
            k := k - nrKernel;
            ri := ImageRecogNode(ri);
        fi;
    od;
    return RECOG.LeafFactorImage(ri, k, g);
  end );

InstallMethod( Lift,
  "for a ready recognition node, a positive integer and a factor element",
  [ IsRecogNode and IsReady, IsPosInt, IsObject ],
  function(ri, k, s)
    local ser, leaf, slp;
    ser := CompositionSeriesOfRecogNode(ri);
    if k > Length(ser.factors) then
        ErrorNoReturn("<k> must be at most the length of the series");
    fi;
    leaf := ser.leaf[k];
    slp := RECOG.LeafFactorLift(ser.leaves[leaf], ser.index[k], s);
    if slp = fail then
        return fail;
    fi;
    return ResultOfStraightLineProgram(slp,
               RECOG.NiceGensWithoutMemory(ri){ser.blocks[leaf]});
  end );

# Check that NiceGens(ri) is the concatenation of one block for each leaf,
# image before kernel, and that each block is mapped onto the nice
# generators of its leaf by the homomorphisms on the way, the earlier
# blocks to the identity. Returns true or a string naming the problem.
RECOG.CheckNiceGensBlocks := function(ri)
  local ser, pos, gens, l, i, check;
  ser := CompositionSeriesOfRecogNode(ri);

  # image first, so the leaves are in reverse order
  pos := 0;
  for l in Reversed([1..Length(ser.leaves)]) do
      if ser.blocks[l] <> [pos+1..pos+Length(NiceGens(ser.leaves[l]))] then
          return "the blocks are not consecutive, image first";
      fi;
      pos := Last(ser.blocks[l]);
  od;
  if pos <> Length(NiceGens(ri)) then
      return "the block lengths do not add up";
  fi;

  # send a generator down to the leaf <l>
  check := function(x, l, expected)
    local node, leaf;
    node := ri;
    leaf := ser.leaves[l];
    while not IsIdenticalObj(node, leaf) do
        if HasKernelRecogNode(node) and KernelRecogNode(node) <> fail
           and ForAny(RECOG.Leaves(KernelRecogNode(node)),
                      n -> IsIdenticalObj(n, leaf)) then
            if not isone(ImageRecogNode(node))(ImageElm(Homom(node), x)) then
                return false;
            fi;
            node := KernelRecogNode(node);
        else
            x := ImageElm(Homom(node), x);
            node := ImageRecogNode(node);
        fi;
    od;
    return isequal(leaf)(x, expected);
  end;

  gens := RECOG.NiceGensWithoutMemory(ri);
  for l in [1..Length(ser.leaves)] do
      for i in [1..Length(ser.blocks[l])] do
          if not check(gens[ser.blocks[l][i]], l,
                       RECOG.NiceGensWithoutMemory(ser.leaves[l])[i]) then
              return "a block is not mapped onto the nice generators of its leaf";
          fi;
      od;
  od;
  return true;
end;

# Self-tests of CompositionSeriesOfRecogNode(ri), with <n> random elements:
# the factor orders, the heights of the generators of the factors, and
# Height, LeafImage and Lift on random elements. Returns true or a string
# naming the problem.
RECOG.CheckCompositionSeries := function(ri, n)
  local ser, gens, k, slp, g, h, s, y, i, res;
  ser := CompositionSeriesOfRecogNode(ri);
  if Product(ser.factors, f -> f.order) <> Size(ri) then
      return "the factor orders do not multiply to the size";
  fi;
  res := RECOG.CheckNiceGensBlocks(ri);
  if res <> true then
      return res;
  fi;

  gens := RECOG.NiceGensWithoutMemory(ri);
  for k in [1..Length(ser.factors)] do
      if ser.gens[k] = [] then
          return "a factor without generators";
      fi;
      for slp in ser.gens[k] do
          g := ResultOfStraightLineProgram(slp, gens);
          if Height(ri, g) <> k then
              return "a generator of a factor has the wrong height";
          fi;
      od;
      if ser.factors[k].series = "Z" and (Length(ser.gens[k]) <> 1
             or LeafImage(ri, k, g) <> 1) then
          return "a cyclic factor without a generator with image 1";
      fi;
  od;
  if Height(ri, One(gens[1])) <> 0 then
      return "the identity does not have height 0";
  fi;

  for i in [1..n] do
      g := PseudoRandom(Grp(ri));
      # strip off one factor after the other
      h := Height(ri, g);
      while h <> 0 do
          if h = fail then
              return "Height fails on an element of the group";
          fi;
          s := LeafImage(ri, h, g);
          y := Lift(ri, h, s);
          if y = fail or Height(ri, y) <> h then
              return "Lift does not return an element of the right height";
          fi;
          if ser.factors[h].series = "Z" then
              if not s in [1..ser.factors[h].order-1]
                 or LeafImage(ri, h, y) <> s then
                  return "LeafImage and Lift do not fit in a cyclic factor";
              fi;
          fi;
          g := g / y;
          k := Height(ri, g);
          if k = fail or k >= h then
              return "dividing by the lift does not lower the height";
          fi;
          h := k;
      od;
  od;
  return true;
end;
