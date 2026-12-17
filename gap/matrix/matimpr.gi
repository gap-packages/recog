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
##  Find an imprimitive action of a matrix group.
##  This should better be (and is now) called "LowIndex".
##
#############################################################################

#
#  Test if the module hm already has a submodule with a
#  short enough orbit.
#  Note: We can tweak what ``short enough" means. I set it to 4d,
#  but if we make it smaller it will speed up the code.
#

RECOG.IndexMaxSub := function( hm, grp, d )
    # Call this function only with a reducible module hm!
    local dim,dimnew,f,i,lastorb,lastsub,orb,sp,spnew,sub,subdim;

    # Here is the invariant subspace
    sub := RECOG.MutableCopyMatOverField(MTX.ProperSubmoduleBasis(hm),
                                         hm.field);
    lastsub := fail;
    lastorb := fail;
    repeat
        TriangulizeMat(sub); # Find Hermite Normal Form
        orb := Orb(grp,sub,
                   RECOG.OnSubspacesByCanonicalBasisOverField(hm.field),
                   rec(storenumbers := true, hashlen := NextPrimeInt(8*d)));
        Enumerate(orb,4*d);
        if not IsClosed(orb) then
            Info(InfoRecog,2,"Did not find nice orbit.");
            if lastsub = fail then
                return fail;
            fi;
            return rec( orb := lastorb,
                        hom := OrbActionHomomorphism(grp,lastorb) );
        fi;
        Info(InfoRecog,2,"Found orbit of length ",Length(orb),
             " of subspaces of dimension ",Length(orb[1]),".");
        subdim := Length(orb[1]);
        if subdim * Length(orb) = d or    # have block system!
           subdim = 1 then                # no hope in this case
            return
                rec(orb := orb,
                    hom := OrbActionHomomorphism(grp,orb));
        fi;
        # we try intersecting the subspaces in the orbit:
        Info(InfoRecog,2,"Calculating intersections...");
        f := hm.field;
        sp := VectorSpace(f,orb[1]);
        dim := Dimension(sp);
        for i in [2..Length(orb)] do
            spnew := Intersection(sp,VectorSpace(f,orb[i]));
            dimnew := Dimension(spnew);
            if dimnew > 0 and dimnew < dim then
                sp := spnew;
                dim := dimnew;
            fi;
        od;
        Info(InfoRecog,2,"Got subspace of dimension ",Dimension(sp));
        if dim = Length(sub) then   # we got nothing new
            Info(InfoRecog,2,"That we already knew, giving up.");
            return
                rec(orb := orb,
                    hom := OrbActionHomomorphism(grp,orb));
        fi;
        lastsub := sub;
        lastorb := orb;
        sub := RECOG.MutableCopyMatOverField(AsList(Basis(sp)), hm.field);
    until false;
end;

RECOG.SmallHomomorphicImageProjectiveGroup := function ( grp )

    local hm, findred, ans, fld, d, i, gens;

    fld := DefaultFieldOfMatrixGroup(grp);
    d := DimensionOfMatrixGroup(grp);

    findred := function( gens )
      local hm,i,j,res;
      i := Length(gens)+1;
      for j in [1..d] do
          gens[i] := PseudoRandom(grp);
          hm := GModuleByMats(gens,fld);
          if not MTX.IsIrreducible(hm) then
              res := RECOG.IndexMaxSub( hm, grp, d );
              if res <> fail then
                  return [res, gens];
              fi;
              if i < LogInt(d,2) then
                  res := findred(gens);
                  if res = false then
                      return false;
                  fi;
                  if res <> fail then
                      return res;
                  fi;
              fi;
          fi;
      od;
      return false;   # go out all the way without success
    end;

    Info(InfoRecog,2,"LowIndex: Trying 10 first elements...");
    for i in [1..10] do   # this is just heuristics!
        gens := [PseudoRandom(grp)];
        hm := GModuleByMats(gens,fld);
        if not MTX.IsIrreducible(hm) then
            ans := findred( gens );
            if ans <> fail and ans <> false then
                return ans;
            fi;
        fi;
        if InfoLevel(InfoRecog) >= 2 then Print(".\c"); fi;
    od;
    if InfoLevel(InfoRecog) >= 2 then Print("\n"); fi;

    return fail;
end;


#! @BeginChunk LowIndex
#! This method is designed for the handling of the Aschbacher class C2
#! (stabiliser of a decomposition of the underlying vector space), but may
#! succeed on other types of input as well. Given <A>G</A> <M> \le PGL(d,q)</M>,
#! the output is either the permutation action of <A>G</A> on a short
#! orbit of subspaces or <K>TemporaryFailure</K>. In the current setup, <Q>short orbit</Q>
#! is defined to have length at most <M>4d</M>.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "LowIndex",
"find an (imprimitive) action on subspaces",
function(ri)
  local res;
  RECOG.SetPseudoRandomStamp(Grp(ri),"LowIndex");
  res := RECOG.SmallHomomorphicImageProjectiveGroup(RECOG.MatrixGrp(ri));
  if res = fail then
      return TemporaryFailure; # FIXME: TemporaryFailure here really correct?
  else
      res := res[1];
      # Now distinguish between a block system and just an orbit:
      if Length(res.orb) * Length(res.orb[1]) <> ri!.dimension then
          Info(InfoRecog,2,"Found orbit of length ",Length(res.orb),
               " - not a block system.");
      else
          Info(InfoRecog,2,"Found block system with ",Length(res.orb),
               " blocks.");
          # A block system: We do a base change isomorphism:
          InitialDataForKernelRecogNode(ri).t := Concatenation(res.orb);
          InitialDataForKernelRecogNode(ri).blocksize := Length(res.orb[1]);
          AddMethod(InitialDataForKernelRecogNode(ri).hints, FindHomMethodsProjective.DoBaseChangeForBlocks, 2000);
          Setimmediateverification(ri,true);
          findgensNmeth(ri).args[1] := Length(res.orb)+3;
          findgensNmeth(ri).args[2] := 5;
      fi;

      # we are done, report the hom:
      SetHomom(ri,RECOG.HomOnRepresentatives(ri,res.hom));
      Setmethodsforimage(ri,FindHomDbPerm);

      return Success;
  fi;
end);

#! @BeginChunk DoBaseChangeForBlocks
#! This method is only called by a hint, for the kernel of the action of a
#! projective group on a system of imprimitivity of its natural module.
#! Alongside with the hint it gets a matrix <M>t</M> whose rows are bases of
#! the blocks, one block after the other, and the common block size. The
#! kernel maps every block to itself, so the base change
#! <M>x \mapsto t x t^{-1}</M> makes all its elements block diagonal. The
#! method reports this base change as an
#! isomorphism and hands the image a hint to
#! <Ref Subsect="Blocks" Style="Text"/>.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "DoBaseChangeForBlocks",
"change basis so that the kernel of a block action is block diagonal",
function(ri)
  # Do the base change:
  local G,H,data,iso,newgens,ti;

  G := Grp(ri);
  ti := ri!.t^-1;
  data := rec(t := ri!.t,ti := ti, stamp := "DoBaseChangeForBlocks");
  newgens := List(GeneratorsOfGroup(G),x->RECOG.HomDoBaseChange(data,x));
  H := GroupWithGenerators(newgens);
  iso := GroupHomByFuncWithData(G,H,RECOG.HomDoBaseChange,data);

  # Now report back:
  SetHomom(ri,iso);
  findgensNmeth(ri).method := FindKernelDoNothing;

  # Inform authorities that the image can be recognised easily:
  InitialDataForImageRecogNode(ri).blocksize := ri!.blocksize;
  AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsProjective.Blocks, 2000);

  return Success;
end);

#! @BeginChunk Blocks
#! This method is only called by a hint, for a projective group of block
#! diagonal matrices whose diagonal blocks all have the same size. The
#! homomorphism is the identity mapping, but the image is recognised with
#! <Ref Subsect="BlocksModScalars" Style="Text"/>, which regards two matrices
#! as equal if each diagonal block of one is a scalar multiple of the
#! corresponding block of the other. The kernel therefore consists of the
#! matrices whose diagonal blocks are all scalar; it is abelian, so its
#! generators come from
#! random elements, and it gets a hint to
#! <Ref Subsect="BlocksBackToMats" Style="Text"/>. For blocks of size 1 the
#! image is trivial and the whole group is passed to the kernel.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "Blocks",
"recognise a block diagonal group block by block modulo scalars",
function(ri)
  # Here we use BlocksModScalars and then get a kernel of scalar blocks
  # altogether mod scalars.
  local blocks,d,hom,i;
  blocks := [];
  d := ri!.dimension;
  for i in [1..d/ri!.blocksize] do
      Add(blocks,[(i-1)*ri!.blocksize+1..i*ri!.blocksize]);
  od;
  # The image consists of the same matrices modulo blockwise scalars.
  MakeImmutable(blocks);
  hom := GroupHomByFuncWithData(Grp(ri),
      GroupWithGenerators(List(GeneratorsOfGroup(Grp(ri)),
          x -> RECOG.HomChangeRanges(blocks, x))),
      RECOG.HomChangeRanges, blocks);
  SetHomom(ri,hom);
  # For the image:
  InitialDataForImageRecogNode(ri).blocks := blocks;
  AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsProjective.BlocksModScalars, 2000);
  # For the kernel:
  # The scalar-block kernel is abelian, so random kernel sampling is enough
  # and avoids under-generating it via the default normal-closure path.
  findgensNmeth(ri).method := FindKernelRandom;
  findgensNmeth(ri).args := [Length(blocks)+10];
  if ri!.blocksize = 1 then
      # BlocksModScalars is trivial in this case, so the whole group is the
      # kernel that must be passed on to BlocksBackToMats.
      findgensNmeth(ri).method := function(ri)
        SetgensN(ri, ShallowCopy(ri!.gensHmem));
        return true;
      end;
      findgensNmeth(ri).args := [];
  fi;
  InitialDataForKernelRecogNode(ri).blocks := blocks;
  AddMethod(InitialDataForKernelRecogNode(ri).hints, FindHomMethodsProjective.BlocksBackToMats, 2000);
  Setimmediateverification(ri, true);
  return Success;
end);

RECOG.HomBackToMats := function(el)
  # We assume that el is block diagonal with the last block being scalar.
  # This just norms this last block to 1.
  local d;
  if IsProjectiveMatrix(el) then
      el := Matrix(el);
  fi;
  d := Length(el);
  return (el[d,d]^-1)*el;
end;

#! @BeginChunk BlocksBackToMats
#! This method is only called by a hint from
#! <Ref Subsect="Blocks" Style="Text"/> for its kernel: a projective group of
#! block diagonal matrices whose diagonal blocks are all scalar. Unlike the
#! image of that node, this group is taken modulo scalar matrices, not modulo
#! blockwise scalars. The method multiplies each matrix by the inverse of its
#! last diagonal entry, so that the last block becomes the identity. Matrices that differ by a scalar factor have the same
#! image, and only scalar matrices map to the identity, so this induces an
#! isomorphism from the projective group onto the matrix group of the images.
#! That group is recognised with <Ref Subsect="BlockScalar" Style="Text"/> on
#! the remaining blocks.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "BlocksBackToMats",
"turn scalar diagonal blocks modulo scalars into a matrix group",
function(ri)
  # This is only called as hint from Blocks, so we know that we in fact
  # have scalar blocks along the diagonal and nothing else.
  local G,H,hom,newgens;
  G := Grp(ri);
  newgens := List(GeneratorsOfGroup(G),RECOG.HomBackToMats);
  H := Group(newgens);
  hom := GroupHomomorphismByFunction(G,H,RECOG.HomBackToMats);
  SetHomom(ri,hom);

  # hints for the image:
  Setmethodsforimage(ri,FindHomDbMatrix);
  InitialDataForImageRecogNode(ri).blocks := ri!.blocks{[1..Length(ri!.blocks)-1]};
  AddMethod(InitialDataForImageRecogNode(ri).hints, FindHomMethodsMatrix.BlockScalar, 2000 );

  # This is an isomorphism:
  findgensNmeth(ri).method := FindKernelDoNothing;

  return Success;
end);
