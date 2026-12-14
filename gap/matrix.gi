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
##  A collection of find homomorphism methods for matrix groups.
##
#############################################################################

# helper for recognition nodes for a matrix group: return the corresponding
# meataxe G-module, either a previously computed one, or a fresh copy.
#
# We do not use an attribute due to questions about the mutability status of
# recog nodes, see <https://github.com/gap-packages/recog/issues/356>.
RECOG.MeataxeModule := function(ri)
  if not IsBound(ri!.meataxemodule) then
      ri!.meataxemodule := GModuleByMats(GeneratorsOfGroup(RECOG.MatrixGrp(ri)),
                                         ri!.field);
  fi;
  return ri!.meataxemodule;
end;

# helper for recognition nodes for a matrix group: test if the group
# acts irreducibly.
#
# We do not use a property due to questions about the mutability status of
# recog nodes, see <https://github.com/gap-packages/recog/issues/356>.
RECOG.IsIrreducible := function(ri)
  if not IsBound(ri!.isirreducible) then
      ri!.isirreducible := MTX.IsIrreducible(RECOG.MeataxeModule(ri));
  fi;
  return ri!.isirreducible;
end;

# helper for recognition nodes for a matrix group: test if the group
# acts absolutely irreducibly.
#
# We do not use a property due to questions about the mutability status of
# recog nodes, see <https://github.com/gap-packages/recog/issues/356>.
RECOG.IsAbsolutelyIrreducible := function(ri)
  if not IsBound(ri!.isabsolutelyirred) then
      ri!.isabsolutelyirred := MTX.IsAbsolutelyIrreducible(RECOG.MeataxeModule(ri));
  fi;
  return ri!.isabsolutelyirred;
end;

RECOG.SetIsAbsolutelyIrreducible := function(ri, flag)
  Assert(0, flag = true or flag = false);
  if IsBound(ri!.isabsolutelyirred) and ri!.isabsolutelyirred <> flag then
    Error("must not change ri!.isabsolutelyirred from ", ri!.isabsolutelyirred, " to ", flag);
  fi;
  ri!.isabsolutelyirred := flag;
  if flag = true then  # absolutely irreducible implies irreducible
    Assert(0, not (IsBound(ri!.isirreducible) and ri!.isirreducible <> true));
    ri!.isirreducible := true;
  fi;
end;

#! @BeginChunk GoProjective
#! This method defines a homomorphism from a matrix group <A>G</A>
#! into the projective group <A>G</A> modulo scalar matrices, which maps each
#! matrix to the projective matrix it represents.
#! The bulk of the work in matrix recognition is done in the projective group
#! setting.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "GoProjective",
"divide out scalars and recognise projectively",
function(ri)
  local hom,q,ranges;
  Info(InfoRecog,2,"Going projective...");
  ranges := Immutable([ [ 1 .. ri!.dimension ] ]);
  hom := GroupHomByFuncWithData(Grp(ri),
             RECOG.ProjectiveGroupOfMatrixGroup(Grp(ri)),
             {ranges, x} -> ProjectiveMatrixNC(StripMemory(x), ranges),
             ranges);
  SetHomom(ri,hom);
  # Now give hints downward:
  Setmethodsforimage(ri,FindHomDbProjective);
  # Make sure that immediate verification is performed to safeguard against the
  # kernel being too small.
  Setimmediateverification(ri, true);
  # note that RecogniseGeneric detects the use of FindHomDbProjective and
  # sets ri!.projective := true for the image
  # the kernel:
  q := Size(ri!.field);
  findgensNmeth(ri).method := FindKernelRandom;
  findgensNmeth(ri).args := [Length(FactorsInt(q-1))+5];
  return Success;
end);

#! @BeginChunk KnownStabilizerChain
#! If a stabilizer chain is already known, then the kernel node is given
#! knowledge about this known stabilizer chain, and the image node is told to
#! use homomorphism methods from the database for permutation groups.
#! If a stabilizer chain of a parent node is already known this is used for
#! the computation of a stabilizer chain of this node. This stabilizer chain
#! is then used in the same way as above.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "KnownStabilizerChain",
"use an already known stabilizer chain for this group",
function(ri)
  local S,hom,G;
  G := Grp(ri);
  if HasStoredStabilizerChain(G) then
      Info(InfoRecog,2,"Already know stabilizer chain, using 1st orbit.");
      S := StoredStabilizerChain(G);
      hom := OrbActionHomomorphism(G,S!.orb);
      SetHomom(ri,hom);
      Setmethodsforimage(ri,FindHomDbPerm);
      InitialDataForKernelRecogNode(ri).StabilizerChainFromAbove := S;
      return Success;
  elif IsBound(ri!.StabilizerChainFromAbove) then
      Info(InfoRecog,2,"Know stabilizer chain for super group, using base.");
      S := StabilizerChain(G,rec( Base := ri!.StabilizerChainFromAbove ));
      Info(InfoRecog,2,"Computed stabilizer chain, size=",Size(S));
      hom := OrbActionHomomorphism(G,S!.orb);
      SetHomom(ri,hom);
      Setmethodsforimage(ri,FindHomDbPerm);
      InitialDataForKernelRecogNode(ri).StabilizerChainFromAbove := S;
      return Success;
  fi;
  return NeverApplicable;
end);

#FindHomMethodsMatrix.SmallVectorSpace := function(ri,G)
#  local d,f,hom,l,method,o,q,r,v,w;
#  d := ri!.dimension;
#  f := ri!.field;
#  q := Size(f);
#  if q^d > 10000 then
#      return false;
#  fi;
#
#  # Now we will for sure find a rather short orbit:
#  # FIXME: adjust to new vector/matrix interface:
#  v := FullRowSpace(f,d);
#  repeat
#      w := Random(v);
#  until not IsZero(w);
#  o := Orbit(G,w,OnRight);
#  hom := ActionHomomorphism(G,o,OnRight);
#
#  Info(InfoRecog,2,"Found orbit of length ",Length(o),".");
#  if Length(o) >= d then
#      l := Minimum(Length(o),3*d);
#      r := RankMat(o{[1..l]});
#      if r = d then
#          # We proved that it is an isomorphism:
#          findgensNmeth(ri).method := FindKernelDoNothing;
#          Info(InfoRecog,2,"Spans rowspace ==> found isomorphism.");
#      else
#          Info(InfoRecog,3,"Rank of o{[1..3*d]} is ",r,".");
#      fi;
#  fi;
#
#  SetHomom(ri,hom);
#  Setmethodsforimage(ri,FindHomDbPerm);
#  return true;
#end;
#
#FindHomMethodsMatrix.IsomorphismPermGroup := function(ri,G)
#  SetHomom(ri,IsomorphismPermGroup(G));
#  findgensNmeth(ri).method := FindKernelDoNothing;
#  Setmethodsforimage(ri,FindHomDbPerm);
#  return true;
#end;

# Returns whether the matrix m is in the compressed representation over the
# field f.
RECOG.IsCompressedOverField := function(m, f)
  if Size(f) = 2 then
      return IsGF2MatrixRep(m);
  fi;
  return Is8BitMatrixRep(m) and Size(DefaultFieldOfMatrix(m)) = Size(f);
end;

# Returns whether the matrix m is in one of GAP's compressed representations.
RECOG.IsCompressedMatrix := m -> IsGF2MatrixRep(m) or Is8BitMatrixRep(m);

# Returns the matrix x stored like the matrices gens: over the field their
# compressed representation belongs to, or over f if they are not
# compressed. Products of matrices in two different representations are
# plain lists, which cannot be hashed. x is returned unchanged if it has an
# entry outside that field, as a scalar multiple of a group element may have
# in a projective node.
RECOG.StoreLikeMatrices := function(f, gens, x)
  if Length(gens) > 0 and RECOG.IsCompressedMatrix(gens[1]) then
      f := DefaultFieldOfMatrix(gens[1]);
  elif not RECOG.IsCompressedMatrix(x) then
      return x;
  fi;

  if RECOG.IsCompressedOverField(x, f)
     or not IsSubset(f, FieldOfMatrixList([x])) then
      return x;
  fi;
  return ImmutableMatrix(f, x);
end;

# Returns the element x stored like the generators of the group of ri. A
# matrix passed to a node of projective matrices stands for one; the
# representative of a projective matrix is stored like theirs.
RECOG.StoreLikeGroup := function(ri, x)
  local gens, m, y;
  if not (IsMatrix(x) or IsProjectiveMatrix(x)) or not IsBound(ri!.field)
     or not IsFinite(ri!.field) then
      return x;
  fi;
  gens := GeneratorsOfGroup(Grp(ri));
  if Length(gens) = 0 or not IsProjectiveMatrix(gens[1]) then
      if not IsMatrix(x) then
          return x;
      fi;
      return RECOG.StoreLikeMatrices(ri!.field, gens, x);
  fi;
  if IsMatrix(x) then
      return ProjectiveMatrixNC(
                 RECOG.StoreLikeMatrices(ri!.field,
                     GeneratorsOfGroup(RECOG.MatrixGrp(ri)), x),
                 BlockRanges(gens[1]));
  fi;
  m := Matrix(x);
  y := RECOG.StoreLikeMatrices(ri!.field,
           GeneratorsOfGroup(RECOG.MatrixGrp(ri)), m);
  if IsIdenticalObj(y, m) then
      return x;
  fi;
  return ProjectiveMatrixNC(y, BlockRanges(x));
end;

# Returns the matrix x compressed over data.field, or fail if x has an entry
# outside that field. In a projective node x may first be divided by a scalar.
RECOG.HomToCompressedOverField := function(data, x)
  if IsProjectiveMatrix(x) then
      x := RECOG.HomToCompressedOverField(
               rec(field := data.field, projective := true), Matrix(x));
      if x = fail then
          return fail;
      fi;
      return ProjectiveMatrixNC(x, data.ranges);
  fi;
  if data.projective then
      x := RECOG.ScaleMatrixIntoField(x, data.field);
      if x = fail then
          return fail;
      fi;
  elif not IsSubset(data.field, FieldOfMatrixList([x])) then
      return fail;
  fi;
  return ImmutableMatrix(data.field, x);
end;

#! @BeginChunk StoredOverLargerField
#! &GAP; can store a matrix over a larger field than the one its entries
#! generate, for example a matrix with entries in <M>GF(2)</M> in the
#! compressed representation over <M>GF(4)</M>. The other methods build their
#! data over the field generated by the entries, and products of matrices in
#! two different compressed representations are plain lists, which cannot be
#! hashed. Matrices with different base domains also need not be equal, even
#! if their entries agree.
#! <P/>
#! This method maps such a group isomorphically onto the same group with all
#! generators compressed over the field generated by their entries. It
#! returns <K>NeverApplicable</K> if the generators are stored that way
#! already, or if &GAP; has no compressed representation over that field.
#! <P/>
#! Methods given as hints and <C>KnownStabilizerChain</C> are tried first,
#! since their data are stored like the group they came with, and so are
#! <C>TrivialGroup</C> and <C>DiagonalMatrices</C>, which only look at single
#! entries. All other methods come after this one.
#! @EndChunk
BindRecogMethod("FindHomMethodsMatrix", "StoredOverLargerField",
"compress the matrices over the field generated by their entries",
function(ri)
  local G, f, gens, newgens, data, H, hom;
  G := Grp(ri);
  f := ri!.field;
  gens := GeneratorsOfGroup(RECOG.MatrixGrp(ri));

  if ForAll(gens, g -> RECOG.IsCompressedOverField(g, f)) then
      return NeverApplicable;
  fi;
  # GAP decides over which fields it has a compressed representation.
  newgens := List(gens, g -> ImmutableMatrix(f, g));
  if not ForAll(newgens, g -> RECOG.IsCompressedOverField(g, f)) then
      return NeverApplicable;
  fi;
  Info(InfoRecog, 2, "Compressing the generators over ", f, ".");
  data := rec(field := f, projective := ri!.projective);
  if IsProjectiveMatrixCollection(G) then
      data.ranges := BlockRanges(GeneratorsOfGroup(G)[1]);
      newgens := List(newgens, g -> ProjectiveMatrixNC(g, data.ranges));
  fi;
  H := GroupWithGenerators(newgens);
  hom := GroupHomByFuncWithData(G, H, RECOG.HomToCompressedOverField, data);
  SetIsInjective(hom, true);
  SetIsSurjective(hom, true);
  SetHomom(ri, hom);
  findgensNmeth(ri).method := FindKernelDoNothing;
  return Success;
end);

#! @BeginCode AddMethod_Matrix_FindHomMethodsGeneric.TrivialGroup
AddMethod(FindHomDbMatrix, FindHomMethodsGeneric.TrivialGroup, 3100);
#! @EndCode

AddMethod(FindHomDbMatrix, FindHomMethodsMatrix.DiagonalMatrices, 1100);

AddMethod(FindHomDbMatrix, FindHomMethodsMatrix.KnownStabilizerChain, 1175);

AddMethod(FindHomDbMatrix, FindHomMethodsMatrix.StoredOverLargerField, 1075);

AddMethod(FindHomDbMatrix, FindHomMethodsGeneric.FewGensAbelian, 1050);

AddMethod(FindHomDbMatrix, FindHomMethodsMatrix.ReducibleIso, 1000);

AddMethod(FindHomDbMatrix, FindHomMethodsMatrix.GoProjective, 900);



###AddMethod( FindHomDbMatrix, FindHomMethodsMatrix.SmallVectorSpace,
###           700, "SmallVectorSpace",
###           "for small vector spaces directly compute an orbit" );
