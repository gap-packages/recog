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
##  Projective matrices, experimental; see projmat.gd.
##
#############################################################################

# Cache of the families of projective matrices: one family per
# characteristic, as for matrices. It must not be flushed, since elements of
# a family made after a flush would not combine with those of the old one.
RECOG.ProjectiveMatrixFamilies := NEW_SORTED_CACHE(false);

RECOG.NewProjectiveMatrixFamily := function()
  local fam;
  fam := NewFamily( "ProjectiveMatrixFamily", IsProjectiveMatrix );
  fam!.type := NewType( fam,
      IsProjectiveMatrixRep and IsNoImmediateMethodsObject );
  return fam;
end;

RECOG.ProjectiveMatrixMixed := function(arg...)
  ErrorNoReturn("a projective matrix combines only with projective ",
                "matrices of its characteristic and block ranges");
end;

# Characteristic(M) goes through BaseDomain, which scans all entries of a
# plain list matrix.
RECOG.ProjectiveMatrixFamily := M -> GET_FROM_SORTED_CACHE(
    RECOG.ProjectiveMatrixFamilies, Characteristic(M[1,1]),
    RECOG.NewProjectiveMatrixFamily);

InstallGlobalFunction( ProjectiveMatrixNC,
  function(M, ranges...)
    local blocks;
    if Length(ranges) = 0 or Length(ranges[1]) = 1 then
      # The block is all of <M>: Immutable returns an immutable <M> itself,
      # where ExtractSubMatrix would copy it.
      blocks := [ Immutable(M) ];
    else
      blocks := List(ranges[1], b -> ExtractSubMatrix(M, b, b));
    fi;
    return Objectify( RECOG.ProjectiveMatrixFamily(M)!.type,
                      [ MakeImmutable(blocks) ] );
  end );

# The ranges of consecutive diagonal blocks of the sizes of the matrices in
# <blocks>.
RECOG.RangesOfBlocks := function(blocks)
  local ranges, d, n, i;
  ranges := [];
  d := 0;
  for i in [ 1 .. Length(blocks) ] do
    n := NrRows(blocks[i]);
    ranges[i] := [ d + 1 .. d + n ];
    d := d + n;
  od;
  return MakeImmutable(ranges);
end;

InstallGlobalFunction( ProjectiveMatrixByBlocksNC,
  blocks -> Objectify( RECOG.ProjectiveMatrixFamily(blocks[1])!.type,
                       [ Immutable(blocks) ] ) );

# The matrix object <M> over the field <R> as a list matrix: GAP neither
# compares nor multiplies matrix objects that are no lists, such as those
# in IsPlistMatrixRep, with list matrices, such as IdentityMat returns.
RECOG.AsListMatrix := function(M, R)
  if IsList(M) then
    return M;
  fi;
  return ImmutableMatrix(R, Unpack(M));
end;

InstallGlobalFunction( ProjectiveMatrixByBlocks,
  function(blocks)
    local p, B, R;
    if not IsList(blocks) or IsEmpty(blocks) then
      ErrorNoReturn("<blocks> must be a non-empty list of matrices");
    fi;
    p := fail;
    for B in blocks do
      if not IsMatrixOrMatrixObj(B) or NrRows(B) = 0 or
         NrCols(B) <> NrRows(B) then
        ErrorNoReturn("<blocks> must be a list of non-empty square matrices");
      fi;
      R := BaseDomain(B);
      if not (IsField(R) and IsFinite(R)) then
        ErrorNoReturn("<blocks> must be defined over finite fields");
      fi;
      if p = fail then
        p := Characteristic(R);
      elif Characteristic(R) <> p then
        ErrorNoReturn("<blocks> must have one characteristic");
      fi;
      if RankMat(B) <> NrRows(B) then
        ErrorNoReturn("<blocks> must be invertible");
      fi;
    od;
    blocks := List(blocks, B -> RECOG.AsListMatrix(B, BaseDomain(B)));
    return ProjectiveMatrixByBlocksNC(blocks);
  end );

InstallGlobalFunction( ProjectiveMatrix,
  function(M, ranges...)
    local d, R, b, i;
    if not IsMatrixOrMatrixObj(M) then
      ErrorNoReturn("<M> must be a matrix");
    fi;
    d := NrRows(M);
    if d = 0 or NrCols(M) <> d then
      ErrorNoReturn("<M> must be a non-empty square matrix");
    fi;
    R := BaseDomain(M);
    if not (IsField(R) and IsFinite(R)) then
      ErrorNoReturn("<M> must be defined over a finite field");
    fi;
    if RankMat(M) <> d then
      ErrorNoReturn("<M> must be invertible");
    fi;
    M := RECOG.AsListMatrix(M, R);

    if Length(ranges) = 0 then
      return ProjectiveMatrixNC(M);
    fi;
    ranges := ranges[1];
    if not (IsList(ranges) and ForAll(ranges, b -> IsList(b) and
            not IsEmpty(b) and b = [ b[1] .. Last(b) ])
            and Concatenation(ranges) = [ 1 .. d ]) then
      ErrorNoReturn("<ranges> must be a partition of [1..", d,
                    "] into ranges, in order");
    fi;
    if Length(ranges) = 1 then
      return ProjectiveMatrixNC(M);
    fi;
    ranges := List(ranges, b -> [ b[1] .. Last(b) ]);
    for b in ranges do
      for i in b do
        if PositionNonZeroInRow(M, i) < b[1] or
           PositionNonZeroInRow(M, i, Last(b)) <= d then
          ErrorNoReturn("<M> must be block diagonal with respect to <ranges>");
        fi;
      od;
    od;
    return ProjectiveMatrixNC(M, ranges);
  end );

InstallMethod( BlockRanges, [ IsProjectiveMatrixRep ],
  pm -> RECOG.RangesOfBlocks(pm![1]) );

InstallMethod( DiagonalBlocks, [ IsProjectiveMatrixRep ], pm -> pm![1] );

InstallMethod( DiagonalBlock, [ IsProjectiveMatrixRep, IsPosInt ],
  { pm, i } -> pm![1][i] );

# The immutable block diagonal matrix with the diagonal blocks <blocks>.
# DirectSumMat stores it over a field containing the base domains of all
# blocks, which may differ, for example GF(2) and GF(4).
RECOG.BlockDiagonalMatrix := function(blocks)
  if Length(blocks) = 1 then
    return Immutable(blocks[1]);
  fi;
  return MakeImmutable(DirectSumMat(blocks));
end;

InstallOtherMethod( Matrix, [ IsProjectiveMatrixRep ],
  pm -> RECOG.BlockDiagonalMatrix(pm![1]) );

# The scalar multiple of <x> whose first non-zero entry in the first row is
# one: one representative per class.
RECOG.ProjectiveNormalForm := x -> x[1, PositionNonZeroInRow(x, 1)]^-1 * x;

InstallMethod( NormalFormOfProjectiveMatrix, [ IsProjectiveMatrixRep ],
  pm -> RECOG.BlockDiagonalMatrix(List(pm![1], RECOG.ProjectiveNormalForm)) );

# Elements with memory get IsProjectiveMatrix from their family, but not the
# representation.
InstallMethod( BlockRanges,
  [ IsProjectiveMatrix and IsObjWithMemory ],
  m -> BlockRanges(StripMemory(m)) );

InstallMethod( DiagonalBlocks,
  [ IsProjectiveMatrix and IsObjWithMemory ],
  m -> DiagonalBlocks(StripMemory(m)) );

InstallMethod( DiagonalBlock,
  [ IsProjectiveMatrix and IsObjWithMemory, IsPosInt ],
  { m, i } -> DiagonalBlock(StripMemory(m), i) );

InstallOtherMethod( Matrix,
  [ IsProjectiveMatrix and IsObjWithMemory ],
  m -> Matrix(StripMemory(m)) );

InstallMethod( NormalFormOfProjectiveMatrix,
  [ IsProjectiveMatrix and IsObjWithMemory ],
  m -> NormalFormOfProjectiveMatrix(StripMemory(m)) );

InstallMethod( ViewObj,
  [ IsProjectiveMatrixRep ],
  function(pm)
    local ranges;
    Print("<projective ");
    ranges := BlockRanges(pm);
    if Length(ranges) > 1 then
      Print("on blocks ", ranges, " ");
    fi;
    ViewObj(Matrix(pm));
    Print(">");
  end );

InstallMethod( PrintObj,
  [ IsProjectiveMatrixRep ],
  function(pm)
    local ranges;
    Print("ProjectiveMatrix( ", Matrix(pm));
    ranges := BlockRanges(pm);
    if Length(ranges) > 1 then
      Print(", ", ranges);
    fi;
    Print(" )");
  end );

InstallMethod( Display,
  [ IsProjectiveMatrixRep ],
  function(pm)
    local ranges;
    Print("projective matrix");
    ranges := BlockRanges(pm);
    if Length(ranges) > 1 then
      Print(" on blocks ", ranges);
    fi;
    Print(":\n");
    Display(Matrix(pm));
  end );

# The code below uses loops rather than List and ForAll, and no helper
# function: at d = 10 over GF(2), each costs a sixth to half a product.
#
# New objects take the family's type, not TypeObj(a): that carries the
# properties already computed for <a>, such as IsOne.

InstallMethod( \*, IsIdenticalObj,
  [ IsProjectiveMatrixRep, IsProjectiveMatrixRep ],
  function(a, b)
    local x, y, c, i;
    x := a![1];
    y := b![1];
    if Length(x) <> Length(y) then
      RECOG.ProjectiveMatrixMixed();
    fi;
    c := [];
    for i in [ 1 .. Length(x) ] do
      if NrRows(x[i]) <> NrRows(y[i]) then
        RECOG.ProjectiveMatrixMixed();
      fi;
      c[i] := x[i] * y[i];
    od;
    return Objectify( FamilyObj(a)!.type, [ MakeImmutable(c) ] );
  end );

InstallMethod( \^,
  [ IsProjectiveMatrixRep, IsInt ],
  function(a, n)
    local x, c, i;
    x := a![1];
    c := [];
    for i in [ 1 .. Length(x) ] do
      c[i] := x[i] ^ n;
    od;
    return Objectify( FamilyObj(a)!.type, [ MakeImmutable(c) ] );
  end );

# A product with an element with memory drops the memory, as it does for
# matrices; GAP's memory objects multiply only with each other.
InstallMethod( \*, IsIdenticalObj,
  [ IsProjectiveMatrixRep, IsProjectiveMatrix and IsObjWithMemory ],
  { a, b } -> a * StripMemory(b) );
InstallMethod( \*, IsIdenticalObj,
  [ IsProjectiveMatrix and IsObjWithMemory, IsProjectiveMatrixRep ],
  { a, b } -> StripMemory(a) * b );

InstallMethod( OneOp, [ IsProjectiveMatrixRep ], a -> a ^ 0 );
InstallMethod( InverseOp, [ IsProjectiveMatrixRep ], a -> a ^ -1 );

InstallMethod( IsOne,
  [ IsProjectiveMatrixRep ],
  function(a)
    local x;
    for x in a![1] do
      if not IsOneProjective(x) then
        return false;
      fi;
    od;
    return true;
  end );

InstallMethod( \=, IsIdenticalObj,
  [ IsProjectiveMatrixRep, IsProjectiveMatrixRep ],
  function(a, b)
    local x, y, i;
    x := a![1];
    y := b![1];
    if Length(x) <> Length(y) then
      RECOG.ProjectiveMatrixMixed();
    fi;
    for i in [ 1 .. Length(x) ] do
      if NrRows(x[i]) <> NrRows(y[i]) then
        RECOG.ProjectiveMatrixMixed();
      fi;
    od;
    for i in [ 1 .. Length(x) ] do
      if not IsEqualProjective(x[i], y[i]) then
        return false;
      fi;
    od;
    return true;
  end );

InstallMethod( Order,
  [ IsProjectiveMatrixRep ],
  a -> Lcm(List(a![1], RECOG.ProjectiveOrder)) );

# Whether the lists of blocks <x> and <y> differ in the number or sizes of
# their blocks.
RECOG.BlockSizesDiffer := { x, y } -> Length(x) <> Length(y) or
    ForAny([ 1 .. Length(x) ], i -> NrRows(x[i]) <> NrRows(y[i]));

InstallMethod( \<, IsIdenticalObj,
  [ IsProjectiveMatrixRep, IsProjectiveMatrixRep ],
  function(a, b)
    if RECOG.BlockSizesDiffer(a![1], b![1]) then
      RECOG.ProjectiveMatrixMixed();
    fi;
    return List(a![1], RECOG.ProjectiveNormalForm) <
           List(b![1], RECOG.ProjectiveNormalForm);
  end );

# Errors instead of answers that ignore the scalars: comparing or multiplying
# with matrices, vectors or projective matrices of another characteristic.
# GAP's \= for objects in different families returns false. A comparison
# with fail stays false.
CallFuncList( function()
  local mixed, pm, other;

  mixed := RECOG.ProjectiveMatrixMixed;
  pm := IsProjectiveMatrix;
  for other in [ IsMultiplicativeElement, IsMatrixOrMatrixObj ] do
    InstallMethod( \=, IsNotIdenticalObj, [ pm, other ], mixed );
    InstallMethod( \=, IsNotIdenticalObj, [ other, pm ], mixed );
    InstallMethod( \<, IsNotIdenticalObj, [ pm, other ], mixed );
    InstallMethod( \<, IsNotIdenticalObj, [ other, pm ], mixed );
  od;

  for other in [ IsMultiplicativeElement, IsMatrixOrMatrixObj, IsVectorObj,
                 IsRowVector ] do
    InstallOtherMethod( \*, IsNotIdenticalObj, [ pm, other ], mixed );
    InstallOtherMethod( \*, IsNotIdenticalObj, [ other, pm ], mixed );
  od;
end, [] );

# Projective matrices are invertible by construction. As matrices must have
# one dimension to generate a group, projective matrices must have the same
# block sizes.
InstallMethod( IsGeneratorsOfMagmaWithInverses,
  [ IsProjectiveMatrixCollection ],
  function(gens)
    local sizes;
    if not IsList(gens) then
      return false;
    fi;
    sizes := List(DiagonalBlocks(gens[1]), NrRows);
    return ForAll(gens, x -> List(DiagonalBlocks(x), NrRows) = sizes);
  end );

# Over finite fields, groups of projective matrices are finite; the generic
# method for IsFinite calls Size.
InstallTrueMethod( IsFinite, IsProjectiveMatrixGroup );

# Errors instead of the generic group methods, which would enumerate the
# group. Recognise the group instead.
CallFuncList( function()
  local refuse, G;

  refuse := function(arg...)
    ErrorNoReturn("refusing to enumerate a group of projective matrices; ",
                  "use recognition instead");
  end;

  G := IsProjectiveMatrixGroup;
  InstallMethod( Size, [ G ], SUM_FLAGS, refuse );
  InstallMethod( Enumerator, [ G ], SUM_FLAGS, refuse );
  InstallMethod( AsList, [ G ], SUM_FLAGS, refuse );
  InstallMethod( AsSSortedList, [ G ], SUM_FLAGS, refuse );
  InstallMethod( Random, [ G ], SUM_FLAGS, refuse );
  InstallMethod( Random, [ IsRandomSource, G ], SUM_FLAGS, refuse );
  InstallMethod( NiceMonomorphism, [ G ], SUM_FLAGS, refuse );
  InstallMethod( \in, IsElmsColls, [ IsProjectiveMatrix, G ], SUM_FLAGS,
                 refuse );
end, [] );

# The generators of <G>, or One(<G>) if it has none.
RECOG.GeneratorsOrOne := function(G)
  local gens;
  gens := GeneratorsOfGroup(G);
  if IsEmpty(gens) then
    return [ One(G) ];
  fi;
  return gens;
end;

InstallMethod( FieldOfProjectiveGroup, [ IsProjectiveMatrixGroup ],
  G -> FieldOfMatrixList(Concatenation(List(RECOG.GeneratorsOrOne(G),
                                            DiagonalBlocks))) );

InstallMethod( DegreeOfProjectiveGroup, [ IsProjectiveMatrixGroup ],
  G -> Sum(DiagonalBlocks(RECOG.GeneratorsOrOne(G)[1]), NrRows) );

# The group of the matrix group <G> modulo scalars, generated by the
# generators of <G> as projective matrices that share one list of ranges.
RECOG.ProjectiveGroupOfMatrixGroup := function(G)
  local gens, ranges;
  gens := GeneratorsOfGroup(G);
  if IsEmpty(gens) then
    gens := [ One(G) ];
  fi;
  ranges := Immutable([ [ 1 .. NrRows(gens[1]) ] ]);
  return GroupWithGenerators(List(gens, x -> ProjectiveMatrixNC(x, ranges)));
end;

# The group of <ri> as a matrix group, for methods that compute with
# entries: Grp(<ri>) itself, or for projective matrices the group generated
# by the representatives of its generators. Its pseudo random elements are
# the representatives of those of Grp(<ri>).
RECOG.MatrixGrp := function(ri)
  if not IsProjectiveMatrixCollection(Grp(ri)) then
    return Grp(ri);
  fi;
  if not IsBound(ri!.matrixgrp) then
    ri!.matrixgrp := GroupWithGenerators(
                         List(GeneratorsOfGroup(Grp(ri)), Matrix));
    ri!.matrixgrp!.pseudorandomfunc :=
        [ rec( func := G -> Matrix(PseudoRandom(G)), args := [ Grp(ri) ] ) ];
  fi;
  return ri!.matrixgrp;
end;

# The representative of the projective matrix <x>; if <x> has memory, with
# the same memory, so that products with it extend the same program.
RECOG.MatrixWithMemory := function(x)
  if IsObjWithMemory(x) then
    return ObjWithMemory(x!.slp, x!.n, Matrix(x!.el));
  fi;
  return Matrix(x);
end;

# The homomorphism from Grp(<ri>) that maps x to the image of Matrix(x)
# under <hom>, a homomorphism from RECOG.MatrixGrp(<ri>) whose images are
# not projective matrices.
RECOG.HomOnRepresentatives := function(ri, hom)
  if not IsProjectiveMatrixCollection(Grp(ri)) then
    return hom;
  fi;
  return GroupHomByFuncWithData(Grp(ri), Range(hom),
             {hom, x} -> ImageElm(hom, Matrix(StripMemory(x))), hom);
end;

# For a homomorphism function <f>(<data>, <x>) on matrices whose image is a
# group of projective matrices: <f> applied to the representative of the
# projective matrix <x>, as a projective matrix with the ranges data.ranges.
RECOG.ProjectiveImage := function(f, data, x)
  x := f(data, Matrix(x));
  if x = fail then
    return fail;
  fi;
  return ProjectiveMatrixNC(x, data.ranges);
end;
