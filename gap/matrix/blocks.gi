#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  This file's authors include Max Neunhöffer, Ákos Seress.
##
##  Copyright of recog belongs to its developers whose names are too numerous
##  to list here. Please refer to the COPYRIGHT file for details.
##
##  SPDX-License-Identifier: GPL-3.0-or-later
##
#############################################################################

RECOG.HomToScalars := function(data,el)
  return ExtractSubMatrix(el,data.poss,data.poss);
end;

#! @BeginChunk DiagonalMatrices
#! This method is successful if and only if all generators of a matrix group
#! <A>G</A> are diagonal matrices. Otherwise, it returns <K>NeverApplicable</K>.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "DiagonalMatrices",
"check whether all generators are diagonal matrices",
function(ri)
  local G,H,d,f,gens,hom,newgens;

  G := Grp(ri);
  d := ri!.dimension;
  if d = 1 then
      Info(InfoRecog,2,"Found dimension 1, going to Scalars method");
      return FindHomMethodsMatrix.Scalar(ri);
  fi;

  gens := GeneratorsOfGroup(G);
  if not ForAll(gens, IsDiagonalMat) then
      return NeverApplicable;
  fi;

  f := ri!.field;
  if not ForAll(gens, RECOG.IsScalarMat) then
      # We quickly know that we want to make a balanced tree:
      ri!.blocks := List([1..d],i->[i]);
      # Note that we cannot tell the upper levels that they should better
      # have made some more generators for the kernel!

      return FindHomMethodsMatrix.BlockScalar(ri);
  fi;

  # Scalar matrices, so go to dimension 1:
  newgens := List(gens,x->ExtractSubMatrix(x,[1],[1]));
  H := Group(newgens);
  hom := GroupHomByFuncWithData(G,H,RECOG.HomToScalars,rec(poss := [1]));
  SetHomom(ri,hom);
  findgensNmeth(ri).method := FindKernelDoNothing;

  # Hint to the image:
  AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsMatrix.Scalar, 4000);

  return Success;
end);

SLPforElementFuncsMatrix.DiscreteLog := function(ri,x)
  local log;
  log := LogFFE(x[1,1],ri!.generator);
  if log = fail then
      return fail;
  fi;
  return StraightLineProgramNC([[1,log]],1);
end;

#! @BeginChunk Scalar
#! TODO
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "Scalar",
"Hint TODO",
function(ri)
  local G,f,gcd,generator,gens,i,l,o,pows,q,rep,slp,subset,z;
  if ri!.dimension > 1 then
      return NotEnoughInformation;
  fi;

  # FIXME: FieldOfMatrixGroup
  G := Grp(ri);
  f := ri!.field;
  o := One(f);
  gens := List(GeneratorsOfGroup(G),x->x[1,1]);
  subset := Filtered([1..Length(gens)], i -> not IsOne(gens[i]));
  if subset = [] then
      return FindHomMethodsGeneric.TrivialGroup(ri);
  fi;
  gens := gens{subset};
  q := Size(f);
  z := PrimitiveRoot(f);
  pows := [LogFFE(gens[1],z)];     # zero cannot occur!
  Add(pows,q-1);
  gcd := Gcd(Integers,pows);
  i := 2;
  while i <= Length(gens) and gcd > 1 do
      pows[i] := LogFFE(gens[i],z);
      Add(pows,q-1);
      gcd := Gcd(Integers,pows);
      i := i + 1;
  od;
  rep := GcdRepresentation(Integers, pows);
  l := [];
  for i in [1..Length(pows)-1] do
      if rep[i] <> 0 then
          Add(l, subset[i]);
          Add(l, rep[i]);
      fi;
  od;
  slp := StraightLineProgramNC([[l]],Length(GeneratorsOfGroup(G)));
  Setslptonice(ri,slp);   # this sets the nice generators
  Setslpforelement(ri,SLPforElementFuncsMatrix.DiscreteLog);
  ri!.generator := z^gcd;
  SetSize(ri, (q-1)/gcd);
  SetFilterObj(ri,IsLeaf);
  return Success;
end);


# Given a matrix `mat`, and a set of indices `poss`,
# check whether the projection to the block mat{poss}{poss}
# is valid -- that is, whether the rows and columns in
# the set poss contain only zero elements outside of the
# positions indicated by poss.
RECOG.IsDiagonalBlockOfMatrix := function(m, poss)
  local a, b, n, i;
  a := First(poss);
  b := Last(poss);
  n := NrRows(m);
  Assert(1, poss = [a..b]);
  Assert(1, NrRows(m) = NrCols(m) and b <= n);
  # check for zeros above
  for i in [1..a-1] do
    if PositionNonZeroInRow(m, i, a-1) <= b then
      return false;
    fi;
  od;
  # check for zeros left and right
  for i in poss do
    if PositionNonZeroInRow(m, i) < a or PositionNonZeroInRow(m, i, b) <= n then
      return false;
    fi;
  od;
  # check for zeros below
  for i in [b+1..n] do
    if PositionNonZeroInRow(m, i, a-1) <= b then
      return false;
    fi;
  od;
  return true;
end;


# Homomorphism used by these recognition methods:
# - FindHomMethodsMatrix.BlockScalar
# - FindHomMethodsProjective.BlocksModScalars
RECOG.HomToDiagonalBlock := function(data,el)
  # Verify el is in the domain of definition of this homomorphism.
  # Assuming the recognition result is correct, this is of course always
  # the case if el is a group element. However, this function may also
  # be called for elements which are not contained in the group.
  # TODO: add a switch to optionally bypass this verification
  # when we definitely don't need it?
  if not RECOG.IsDiagonalBlockOfMatrix(el, data.poss) then
    return fail;
  fi;

  return ExtractSubMatrix(el,data.poss,data.poss);
end;

RECOG.FindKernelBlockScalar := function(ri)
  local gens, s, x, y, z;
  gens := [];
  # Notation:
  #   G    = Grp(ri), with generators g_i = ri!.gensHmem[i]; it consists of
  #          diagonal matrices, so it is abelian
  #   phi  = Homom(ri)
  #   H    = Grp(ImageRecogNode(ri)), the image of phi
  #   K    = the kernel of phi; this function computes generators for it,
  #          from which KernelRecogNode(ri) is built later
  #   n_j  = the nice generators of H, j = 1, ..., k
  #   p_j  = ri!.pregensfacwithmem[j], a preimage of n_j under phi: the SLP
  #          that expresses n_j in the phi(g_i), evaluated on the g_i
  #   P    = the subgroup of G generated by p_1, ..., p_k; phi(P) = H
  #
  # H is recognised by BlockScalar and Scalar nodes, whose leaves are
  # cyclic with one nice generator each. So (n_1, ..., n_k) is a
  # polycyclic generating sequence of H: with H_j = <n_j, ..., n_k> and
  # o_j = |H_j : H_(j+1)|, the size of the leaf of n_j, every h in H is
  # n_1^e_1 * ... * n_k^e_k for unique 0 <= e_j < o_j. SLPforElement in H
  # returns this word, by a discrete logarithm in each leaf. Call it nf(h),
  # the *normal form* of h.
  #
  # For x in G define the *residual* of x as r(x) := x * y, where y in P is
  # nf(phi(x^-1)) evaluated on p_1, ..., p_k. As phi(y) = phi(x)^-1, we have
  # r(x) in K, and x in r(x) * P.
  #
  # Claim: K is generated by the r(g_i) and the r(p_j).
  #
  # (1) Let R <= K be the group generated by the r(g_i). From
  #     g_i in r(g_i) * P we get G = R * P, and then K = R * (K \cap P)
  #     because R <= K.
  #
  # (2) K \cap P is generated by the r(p_j). Each r(p_j) lies in K, and in
  #     P as a product of elements of P. They generate K \cap P because
  #     nf(n_j^-1) = n_j^(o_j-1) * w_j, where w_j = nf(n_j^-o_j) is a word in
  #     n_(j+1), ..., n_k. So r(p_j) = p_j^o_j * w_j(p_1, ..., p_k) is the
  #     power relation n_j^o_j * w_j = 1 of H, evaluated on the p_j. These k
  #     relations define H as an abelian group on n_1, ..., n_k, and P is an
  #     abelian group generated by the p_j, so the kernel K \cap P of
  #     phi : P -> H is generated by the values of these relations on the
  #     p_j, which are the residuals r(p_j).
  #
  # Neither kind suffices alone. The r(p_j) lie in P, which need not
  # contain K. And R can be smaller than K: let G be generated by
  # g = diag(z, z^4) over GF(7) with z = Z(7), and phi the second diagonal
  # entry. Then n_1 = z^2 = phi(g)^-1 and p_1 = g^-1, so r(g) = g * p_1 = 1,
  # while K has order 2 and is generated by r(p_1) = p_1^3 = diag(z^3, 1).
  #
  # r(x) uses phi(x^-1) and not phi(x): nf(n_j) = n_j, so the analogous
  # p_j^-1 * nf(phi(p_j))(p_1, ..., p_k) is trivial.
  for x in Concatenation(ri!.gensHmem, ri!.pregensfacwithmem) do
      s := SLPforElement(ImageRecogNode(ri), ImageElm(Homom(ri), x!.el^-1));
      if s = fail then
          return fail;
      fi;
      y := ResultOfStraightLineProgram(s, ri!.pregensfacwithmem);
      z := x * y;
      # Keep only genuinely non-trivial residuals; duplicate removal happens
      # later in the generic recursion code.
      if not isone(ri)(z) then
          Add(gens, z);
      fi;
  od;
  SetgensN(ri, gens);
  return true;
end;

#! @BeginChunk BlockScalar
#! This method is only called by a hint. Alongside with the hint it gets
#! a block decomposition respected by the matrix group <A>G</A> to be recognised
#! and the promise that all diagonal blocks of all group elements
#! will only be scalar matrices. This method recursively builds a balanced tree
#! and does scalar recognition in each leaf.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "BlockScalar",
"Hint TODO",
function(ri)
  # We assume that ri!.blocks is a list of ranges where the non-trivial
  # scalar blocks are. Note that their length does not have to sum up to
  # the dimension, because some blocks at the end might already be trivial.
  local G,H,data,hom,middle,newgens,nrblocks;
  G := Grp(ri);
  nrblocks := Length(ri!.blocks);  # this is always >= 1

  # Cut blocks in half
  middle := QuoInt(nrblocks,2)+1;   # the first one taken
  data := rec(poss := [ri!.blocks[middle][1]..Last(ri!.blocks[nrblocks])]);
  newgens := List(GeneratorsOfGroup(G),x->RECOG.HomToDiagonalBlock(data,x));
  H := GroupWithGenerators(newgens);
  hom := GroupHomByFuncWithData(G,H,RECOG.HomToDiagonalBlock,data);
  SetHomom(ri,hom);


  if nrblocks <= 2 then   # the image is only one block
      # go directly to scalars in that case:
      Assert(0, data.poss = ri!.blocks[nrblocks]);
      AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsMatrix.Scalar, 2000);

      if nrblocks = 1 then     # no kernel:
          findgensNmeth(ri).method := FindKernelDoNothing;
          return Success;
      fi;
  else
      # the image are the last few blocks:
      InitialDataForImageRecogNode(ri).blocks := List(ri!.blocks{[middle..nrblocks]},
                                   x->x - (ri!.blocks[middle][1]-1));
      AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsMatrix.BlockScalar, 2000);
  fi;

  # the kernel is the first few blocks (can be only one!):
  findgensNmeth(ri).method := RECOG.FindKernelBlockScalar;
  findgensNmeth(ri).args := [];
  InitialDataForKernelRecogNode(ri).blocks := ri!.blocks{[1..middle-1]};
  AddMethod(InitialDataForKernelRecogNode(ri).hints, FindHomMethodsMatrix.BlockScalar, 2000);
  Setimmediateverification(ri,true);
  return Success;
end);

# A helper function for base changes:
RECOG.HomDoBaseChange := function(data,el)
  return data.t*el*data.ti;
end;

RECOG.CleanRow := function( basis, vec, extend, dec)
  local c,firstnz,i,j,lc,len,lev,mo,newpiv,pivs;
  # INPUT
  # basis: record with fields
  #        pivots   : integer list of pivot columns of basis matrix
  #        vectors : matrix of basis vectors in semi echelon form
  # vec  : vector of same length as basis vectors
  # extend : boolean value indicating whether the basis will we extended
  #          note that for the greased case also the basis vectors before
  #          the new one may be changed
  # OUTPUT
  # returns decomposition of vec in the basis, if possible.
  # otherwise returns 'fail' and adds cleaned vec to basis and updates
  # pivots
  # NOTES
  # destructive in both arguments

  # Clear dec vector if given:
  if dec <> fail then
    MultVector(dec,Zero(dec[1]));
  fi;

  # First a little shortcut:
  firstnz := PositionNonZero(vec);
  if firstnz > Length(vec) then
      return true;
  fi;

  len := Length(basis.vectors);
  i := 1;

  for j in [i..len] do
    if basis.pivots[j] >= firstnz then
      c := vec[ basis.pivots[ j ] ];
      if not IsZero( c ) then
        if dec <> fail then
          dec[ j ] := c;
        fi;
        AddVector( vec, basis.vectors[ j ], -c );
      fi;
    fi;
  od;

  newpiv := PositionNonZero( vec );
  if newpiv = Length( vec ) + 1 then
    return true;
  else
    if extend then
      c := vec[newpiv]^-1;
      MultVector( vec, vec[ newpiv ]^-1 );
      if dec <> fail then
        dec[len+1] := c;
      fi;
      Add( basis.vectors, vec );
      Add( basis.pivots, newpiv );
    fi;
    return false;
  fi;
end;

RECOG.FindAdjustedBasis := function(l)
  # l must be a list of matrices coming from MTX.BasesCompositionSeries.
  # The returned block ranges are the coordinate ranges of the successive
  # composition factors in the adjusted basis. They are contiguous, disjoint,
  # increasing, and together cover the whole new basis.
  local blocks,i,pos,seb,v;
  blocks := [];
  seb := rec( vectors := [], pivots := [] );
  pos := 1;
  for i in [2..Length(l)] do
      for v in l[i] do
          RECOG.CleanRow(seb,ShallowCopy(v),true,fail);
      od;
      Add(blocks,[pos..Length(seb.vectors)]);
      pos := Length(seb.vectors)+1;
  od;
  ConvertToMatrixRep(seb.vectors);
  return rec(base := seb.vectors, baseinv := seb.vectors^-1, blocks := blocks);
end;

#! @BeginChunk ReducibleIso
#! This method determines whether a matrix group <A>G</A> acts irreducibly.
#! If yes, then it returns <K>NeverApplicable</K>. If <A>G</A> acts reducibly then
#! a composition series of the underlying module is computed and a base
#! change is performed to write <A>G</A> in a block lower triangular form.
#! Since it is known the image will be in block lower triangular form, a
#! hint is set to ensure that recognition on the image uses the method
#! <Ref Subsect="BlockLowerTriangular" Style="Text"/>.
#! 
#! Note that this method is implemented in a way such that it can also be
#! used as a method for a projective group <A>G</A>. In that case the
#! recognition node has the <C>!.projective</C> component bound
#! to <K>true</K> and this information is passed down to image and kernel.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "ReducibleIso",
"use the MeatAxe to find invariant subspaces",
# alternative comment:
#"use MeatAxe to find a composition series, do base change",
function(ri)
  # First we use the MeatAxe to find an invariant subspace:
  local G,H,bc,compseries,hom,newgens;

  G := Grp(ri);
  RECOG.SetPseudoRandomStamp(G,"ReducibleIso");

  # Report enduring failure if irreducible:
  if RECOG.IsIrreducible(ri) then
      return NeverApplicable;
  fi;

  # Now compute a composition series:
  compseries := MTX.BasesCompositionSeries(RECOG.MeataxeModule(ri));
  bc := RECOG.FindAdjustedBasis(compseries);

  Info(InfoRecog,2,"Found composition series with block sizes ",
       List(bc.blocks,Length)," (dim=",ri!.dimension,")");

  # Do the base change:
  newgens := List(GeneratorsOfGroup(G),x->bc.base*x*bc.baseinv);
  H := GroupWithGenerators(newgens);
  hom := GroupHomByFuncWithData(G,H,RECOG.HomDoBaseChange,
                                rec(t := bc.base,ti := bc.baseinv, stamp := "ReducibleIso"));

  # Now report back:
  SetHomom(ri,hom);
  findgensNmeth(ri).method := FindKernelDoNothing;

  # Inform authorities that the image can be recognised easily:
  InitialDataForImageRecogNode(ri).blocks := bc.blocks;
  AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsMatrix.BlockLowerTriangular, 4000);

  return Success;
end);

# Given a matrix `mat` and a list of index sets `blocks`,
# verify that the matrix has block lower triangular shape
# with respect to the given blocks.
RECOG.IsBlockLowerTriangularWithBlocks := function(mat, blocks)
  local a, b, n, row;
  n := NrRows(mat);
  Assert(1, NrCols(mat) = n);
  Assert(1, Concatenation(blocks) = [1..n]);
  for b in blocks do
    a := First(b);
    Assert(1, b = [a..Last(b)]);
    # Verify that there are only zeros above each block
    for row in [1..a-1] do
      if PositionNonZeroInRow(mat, row, a-1) <= Last(b) then
        return false;
      fi;
    od;
  od;
  return true;
end;

# Homomorphism method used by FindHomMethodsMatrix.BlockLowerTriangular.
RECOG.HomOntoBlockDiagonal := function(data,el)
  local m, x;

  # Verify el is in the domain of definition of this homomorphism.
  # Assuming the recognition result is correct, this is of course always
  # the case if el is a group element. However, this function may also
  # be called for elements which are not contained in the group.
  if not RECOG.IsBlockLowerTriangularWithBlocks(el,data.blocks) then
    return fail;
  fi;

  m := ZeroMutable(el);
  for x in data.blocks do
    CopySubMatrix(el, m, x, x, x, x);
  od;
  return m;
end;

#! @BeginChunk BlockLowerTriangular
#! This method is only called when a hint was passed down from the method
#! <Ref Subsect="ReducibleIso" Style="Text"/>. In that case, it knows that a
#! base change to block lower triangular form has been performed. The method
#! can then immediately find a homomorphism by mapping to the diagonal blocks.
#! It sets up this homomorphism and gives hints to image and kernel. For the
#! image, the method <Ref Subsect="BlockDiagonal" Style="Text"/> is used and
#! for the kernel, the method <Ref Subsect="LowerLeftPGroup" Style="Text"/>
#! is used.
#! 
#! Note that this method is implemented in a way such that it can also be
#! used as a method for a projective group <A>G</A>. In that case the
#! recognition node has the <C>!.projective</C> component bound
#! to <K>true</K> and this information is passed down to image and kernel.
#! @EndChunk
#! @BeginCode FindHomMethodsMatrix.BlockLowerTriangular
BindRecogMethod("FindHomMethodsMatrix", "BlockLowerTriangular",
"for a group generated by block lower triangular matrices",
function(ri)
  # This is only used coming from a hint, we know what to do:
  # A base change was done to get block lower triangular shape.
  # We first do the diagonal blocks, then the lower p-part:
  local G,H,data,hom,newgens;
  G := Grp(ri);
  data := rec( blocks := ri!.blocks );
  newgens := List(GeneratorsOfGroup(G),
                  x->RECOG.HomOntoBlockDiagonal(data,x));
  Assert(0, not fail in newgens);
  H := GroupWithGenerators(newgens);
  hom := GroupHomByFuncWithData(G,H,RECOG.HomOntoBlockDiagonal,data);
  SetHomom(ri,hom);

  # Now give hints downward:
  InitialDataForImageRecogNode(ri).blocks := ri!.blocks;
  AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsMatrix.BlockDiagonal, 2000);
  findgensNmeth(ri).method := RECOG.FindKernelLowerLeftPGroup;
  findgensNmeth(ri).args := [];
  AddMethod(InitialDataForKernelRecogNode(ri).hints, FindHomMethodsMatrix.LowerLeftPGroup, 2000);
  InitialDataForKernelRecogNode(ri).blocks := ri!.blocks;
  return Success;
end);
#! @EndCode

#! @BeginChunk BlockDiagonal
#! This method is only called when a hint was passed down from the method
#! <Ref Subsect="BlockLowerTriangular" Style="Text"/>.
#! In that case, it knows that the group is in block diagonal form.
#! The method is used both in the matrix- and the projective case.
#! 
#! The method immediately delegates to projective methods handling
#! all the diagonal blocks projectively. This is done by giving a hint
#! to the image to use the method
#! <Ref Subsect="BlocksModScalars" Style="Text"/>.
#! The method for the kernel then has to deal with only scalar blocks,
#! either projectively or with scalars, which is again done by giving a hint
#! to either use <Ref Subsect="BlockScalar" Style="Text"/> or
#! <Ref Subsect="BlockScalarProj" Style="Text"/> respectively.
#! 
#! Note that this method is implemented in a way such that it can also be
#! used as a method for a projective group <A>G</A>. In that case the
#! recognition node has the <C>!.projective</C> component bound
#! to <K>true</K> and this information is passed down to image and kernel.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "BlockDiagonal",
"for groups generated by block diagonal matrices",
function(ri)
  # This is only called by a hint, so we know what we have to do:
  # We do all the blocks projectively and thus are left with scalar blocks.
  # In the projective case we still do the same, the BlocksModScalars
  # will automatically take care of the projectiveness!
  SetHomom(ri, IdentityMapping(Grp(ri)));
  # Now give hints downward:
  InitialDataForImageRecogNode(ri).blocks := ri!.blocks;
  AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsProjective.BlocksModScalars, 2000);
  # We go to projective, although it would not matter here, because we
  # gave a working hint anyway:
  Setmethodsforimage(ri,FindHomDbProjective);

  # the kernel:
  # The kernel is abelian, so we don't need to do normal closures.
  findgensNmeth(ri).method := FindKernelRandom;
  findgensNmeth(ri).args := [Length(ri!.blocks)+10];
  # In the projective case we have to do a trick: We use an isomorphism
  # to a matrix group by multiplying things such that the last block
  # becomes an identity matrix:
  if ri!.projective then
      AddMethod(InitialDataForKernelRecogNode(ri).hints,
                FindHomMethodsProjective.BlockScalarProj,
                2000);
  else
      AddMethod(InitialDataForKernelRecogNode(ri).hints, FindHomMethodsMatrix.BlockScalar, 2000);
  fi;
  InitialDataForKernelRecogNode(ri).blocks := ri!.blocks;
  Setimmediateverification(ri, true);
  return Success;
end);

# Extract one strict lower block diagonal from a matrix that is written in the
# basis described by `blocks`, and flatten the extracted entries into a single
# row vector.
#
# Arguments:
#   `m`: matrix in the adjusted basis used by `ReducibleIso`; it may carry
#        memory, but row access must behave exactly like for an ordinary matrix.
#   `layer`: 1-based index of the strict lower block diagonal to extract.
#        `layer = 1` means block positions `(2,1),(3,2),...`;
#        `layer = 2` means `(3,1),(4,2),...`; and so on.
#   `blocks`: increasing list of disjoint contiguous index ranges describing
#        the diagonal blocks. The intended invariant is
#        `Concatenation(blocks) = [1..Length(m)]`.
#   `lens`: layer lengths as returned by `RECOG.ComputeExtractionLayerLengths`.
#        If `basisOfFieldExtension <> fail`, then the caller must already have
#        multiplied these lengths by `Length(basisOfFieldExtension)`.
#   `basisOfFieldExtension`: either `fail` for prime fields, or a basis of the
#        coefficient field over its prime field. In the latter case the result
#        is expanded to prime-field coordinates via `BlownUpVector`.
#
# This helper does not do any row reduction and does not modify `m`; the
# callers perform the linear algebra and mirror it by multiplying group
# elements. In particular, if `m` is the identity matrix and `blocks` really do
# describe a partition of the basis, then the result must be the zero vector.
RECOG.ExtractLowStuff := function(m,layer,blocks,lens,basisOfFieldExtension)
  local block,i,j,k,l,pos,v,what,where;
  Assert(1, ForAll(blocks, b -> Length(b) > 0 and b = [b[1]..Last(b)]));
  Assert(1, Concatenation(blocks) = [1..Length(m)]);
  Assert(1, layer in [1..Length(lens)]);
  v := ZeroVector(lens[layer],m[1]);
  pos := 0;
  i := layer+1;
  l := Length(blocks);
  # Extract the blocks with block coordinates (i,1)..(l,l-i+1):
  for j in [1..l-i+1] do
      block := [j+i-1,j];
      what := blocks[block[2]];
      for k in blocks[block[1]] do
          where := [pos+1..pos+Length(what)];
          CopySubVector(m[k],v,what,where);
          pos := pos + Length(what);
      od;
  od;
  # `m` may be a scalar multiple of a matrix with identity diagonal blocks, as
  # the elements of a lower left p-group are in a projective node. The entries
  # of the latter are returned.
  if not IsOne(m[1,1]) then
      MultVector(v,m[1,1]^-1);
  fi;
  if basisOfFieldExtension <> fail then
      # needed because we assume for example in
      # SLPforElementFuncsMatrix.LowerLeftPGroup that we work
      # over a field of order p (not a p power)
      return BlownUpVector(basisOfFieldExtension, v);
  fi;
  return v;
end;

# For a block decomposition as above, compute the number of field entries on
# each strict lower block diagonal. Entry `i` corresponds to `layer = i`, i.e.
# to block positions `(i+1,1),(i+2,2),...`.
RECOG.ComputeExtractionLayerLengths := function(blocks)
  local block,i,j,l,len,lens;
  Assert(1, ForAll(blocks, b -> Length(b) > 0 and b = [b[1]..Last(b)]));
  if Length(blocks) > 0 then
      Assert(1, Concatenation(blocks) = [1..Last(Last(blocks))]);
  fi;
  lens := [];
  l := Length(blocks);
  for i in [2..Length(blocks)] do
      len := 0;
      for j in [1..l-i+1] do
          block := [j+i-1,j];
          len := len + Length(blocks[block[1]]) * Length(blocks[block[2]]);
      od;
      Add(lens,len);
  od;
  return lens;
end;

RECOG.FindKernelLowerLeftPGroup := function(ri)
    local basisOfFieldExtension,curlay,done,el,f,i,l,lens,lvec,nothingnew,pivots,pos,ready,
          rifac,s,v,x,y;

    Info(InfoRecog, 2, "Running FindKernelLowerLeftPGroup...");
    f := ri!.field;
    l := [];       # here we collect generators of N
    lvec := [];    # the linear part of the layer cleaned out by the gens
    pivots := [];  # pairs of numbers indicating the layer and pivot columns
                   # this will stay strictly increasing (lexicographically)
    lens := RECOG.ComputeExtractionLayerLengths(ri!.blocks);

    if not IsPrimeField(f) then
        # The p-group routines below work over the prime field, so each entry
        # in an extracted layer contributes one coordinate per basis vector of
        # the field extension.
        basisOfFieldExtension := CanonicalBasis(f);  # a basis over the prime field
        lens := lens * Length(basisOfFieldExtension);
    else
        basisOfFieldExtension := fail;
    fi;

    nothingnew := 0;   # we count until we produced 10 new generators
                       # giving no new dimension
    rifac := ImageRecogNode(ri);
    while nothingnew < 10 do
        x := RandomElm(ri,"KERNEL",true).el;
        Assert(2, ValidateHomomInput(ri, x));
        s := SLPforElement(rifac,ImageElm( Homom(ri), x!.el ));
        y := ResultOfStraightLineProgram(s, ri!.pregensfacwithmem);
        x := x^-1 * y;   # this is in the kernel

        # Now clean out this vector and remember what we did:
        curlay := 1;
        v := RECOG.ExtractLowStuff(x,curlay,ri!.blocks,lens,basisOfFieldExtension);
        Assert(1, not IsOne(x) or IsZero(v));
        pos := PositionNonZero(v);
        i := 1;
        done := 0*[1..Length(lvec)];   # this refers to the current gens
        ready := false;
        while not ready do
            # Find out where there is something left:
            while pos > Length(v) do
                curlay := curlay + 1;
                if curlay <= Length(lens) then
                    v := RECOG.ExtractLowStuff(x,curlay,ri!.blocks,lens,basisOfFieldExtension);
                    Assert(1, not IsOne(x) or IsZero(v));  # IsOne(x) should imply IsZero(v)
                    pos := PositionNonZero(v);
                else
                    ready := true;   # x is now equal to the identity!
                    break;
                fi;
            od;
            # Either there is something left in this layer or we are done
            if ready then break; fi;

            # Clean out this layer:
            while i <= Length(l) and pivots[i][1] <= curlay do
                if pivots[i][1] = curlay then
                    # we might have jumped over a layer
                    done := -v[pivots[i][2]];
                    if not IsZero(done) then
                        AddVector(v,lvec[i],done);
                        x := x * l[i]^IntFFE(done);
                        Assert(1, not IsOne(x) or IsZero(v));  # IsOne(x) should imply IsZero(v)
                    fi;
                fi;
                i := i + 1;
            od;
            pos := PositionNonZero(v);
            if pos <= Length(v) then  # something left here!
                ready := true;
            fi;
        od;
        # Now we have cleaned out x until one of the following happened:
        #   x is the identity (<=> curlay > Length(lens))
        #   x has been cleaned up to some layer and is not yet zero
        #     in that layer (<=> pos <= Length(v))
        #     then a power of x will be a new generator in that layer and
        #     has to be added in position i in the list of generators
        if curlay <= Length(lens) then   # a new generator
            Assert(1, not IsOne(x));
            # Now find a new pivot:
            el := v[pos]^-1;
            MultVector(v,el);
            x := x ^ IntFFE(el);
            Assert(1, not IsOne(x));
            Add(l,x,i);
            Add(lvec,v,i);
            Add(pivots,[curlay,pos],i);
            nothingnew := 0;
        else
            nothingnew := nothingnew + 1;
        fi;
    od;

    # Now make sure those things get handed down to the kernel:
    InitialDataForKernelRecogNode(ri).gensNvectors := lvec;
    InitialDataForKernelRecogNode(ri).gensNpivots := pivots;
    InitialDataForKernelRecogNode(ri).blocks := ri!.blocks;
    InitialDataForKernelRecogNode(ri).lens := lens;
    InitialDataForKernelRecogNode(ri).basisOfFieldExtension := basisOfFieldExtension;
    # this is stored on the upper level:
    SetgensN(ri,l);
    ri!.leavegensNuntouched := true;
    return true;
end;

# computes a straight line program (SLP) for an element <g> of a p-group
# described by <ri> (that corresponds to a matrix group consisting of lower
# triangular matrices).
# The SLP is constructed by using matrices forming a pcgs (polycyclic
# generating sequence) to cancel out the
# entries in <g>. The coefficients of the process create the SLP.
# TODO Max H. wants to rewrite the code to work row-by-row
# instead of blockwise; that should result in both simpler and faster code.
SLPforElementFuncsMatrix.LowerLeftPGroup := function(ri,g)
  # First project and calculate the vector:
  local done,h,i,l,layer,pow;
  l := [];
  i := 1;
  for layer in [1..Length(ri!.lens)] do
      h := RECOG.ExtractLowStuff(g,layer,ri!.blocks,ri!.lens,
                                 ri!.basisOfFieldExtension);
      while i <= Length(ri!.gensNvectors) and ri!.gensNpivots[i][1] = layer do
          done := h[ri!.gensNpivots[i][2]];
          if not IsZero(done) then
              AddVector(h,ri!.gensNvectors[i],-done);
              pow := IntFFE(done);
              g := NiceGens(ri)[i]^(-pow) * g;
              Add(l,i);
              Add(l,IntFFE(done));
          fi;
          i := i + 1;
      od;
      if not IsZero(h) then
          return fail;
      fi;
  od;
  if Length(l) = 0 then
      l := [1, 0];
  fi;
  return StraightLineProgramNC([l], Length(ri!.gensNvectors));
end;

BindGlobal("CalcStdPresentationLowerLeftPGroup",
function(ri)
  local f, fgens, i, ng, p, rels, rhs, slp, rank, pres, j;

  ng := NiceGens(ri);
  rank := Length(ng);
  f := FreeGroup(rank);
  fgens := GeneratorsOfGroup(f);
  p := Characteristic(ri!.field);
  rels := [];

  for i in [1..rank] do
      slp := SLPforElement(ri, ng[i]^p);
      if slp = fail then
          ErrorNoReturn("LowerLeftPGroup power relation rewrite failed");
      fi;
      rhs := ResultOfStraightLineProgram(slp, fgens);
      Add(rels, fgens[i]^p * rhs^-1);

      for j in [1..i-1] do
          slp := SLPforElement(ri, ng[i]^ng[j]);
          if slp = fail then
              ErrorNoReturn("LowerLeftPGroup conjugation rewrite failed");
          fi;
          rhs := ResultOfStraightLineProgram(slp, fgens);
          Add(rels, (fgens[i]^fgens[j]) * rhs^-1);
      od;
  od;

  pres := f / rels;
  SetStdPresentation(ri, pres);
end);

#! @BeginChunk LowerLeftPGroup
#! This method is only called by a hint from <Ref Subsect="BlockLowerTriangular" Style="Text"/>
#! as the kernel of the homomorphism mapping to the diagonal blocks.
#! The method uses the fact that this kernel is a <M>p</M>-group where
#! <M>p</M> is the characteristic of the underlying field. It exploits
#! this fact and uses this special structure to find nice generators
#! and a method to express group elements in terms of these. Internally it
#! works layer-by-layer with the strict lower block diagonals determined by
#! <C>ri!.blocks</C>; the auxiliary data <C>ri!.lens</C> records the length of
#! each extracted layer, measured over the prime field if
#! <C>ri!.basisOfFieldExtension</C> is bound to a non-<K>fail</K> value.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "LowerLeftPGroup",
"Hint TODO",
function(ri)
  local f,p;
  # Do we really have our favorite situation?
  if not (IsBound(ri!.blocks) and
          IsBound(ri!.lens) and
          IsBound(ri!.basisOfFieldExtension) and
          IsBound(ri!.gensNvectors) and
          IsBound(ri!.gensNpivots)) then
      return NotEnoughInformation;
  fi;
  # We are done, because we can do linear algebra:
  f := ri!.field;
  p := Characteristic(f);
  SetFilterObj(ri,IsLeaf);
  Setslpforelement(ri,SLPforElementFuncsMatrix.LowerLeftPGroup);
  SetCalcStdPresentation(ri, CalcStdPresentationLowerLeftPGroup);
  SetSize(ri,p^Length(ri!.gensNvectors));
  return Success;
end);
