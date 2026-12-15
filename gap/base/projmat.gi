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

# One family per characteristic, as for matrices. Never flushed: an element
# made after a flush would get a new family and no longer combine with older
# ones.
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

# One list of ranges per dimension for a single block, shared by all
# projective matrices made without ranges, so that products and comparisons
# find their ranges identical.
RECOG.SingleBlockRangesCache := NEW_SORTED_CACHE(false);

RECOG.SingleBlockRanges := d -> GET_FROM_SORTED_CACHE(
    RECOG.SingleBlockRangesCache, d, {} -> Immutable([ [ 1 .. d ] ]));

InstallGlobalFunction( ProjectiveMatrixNC,
  function(M, ranges...)
    local diag;
    if Length(ranges) = 0 then
      ranges := RECOG.SingleBlockRanges(NrRows(M));
    else
      ranges := Immutable(ranges[1]);
    fi;
    if Length(ranges) = 1 then
      # The block is all of <M>: Immutable returns an immutable <M> itself,
      # where ExtractSubMatrix would copy it.
      diag := [ Immutable(M) ];
    else
      diag := List(ranges, b -> ExtractSubMatrix(M, b, b));
    fi;
    return Objectify( RECOG.ProjectiveMatrixFamily(M)!.type,
                      [ MakeImmutable(diag), ranges ] );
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
  function(blocks, ranges...)
    if Length(ranges) > 0 then
      ranges := Immutable(ranges[1]);
    elif Length(blocks) = 1 then
      ranges := RECOG.SingleBlockRanges(NrRows(blocks[1]));
    else
      ranges := RECOG.RangesOfBlocks(blocks);
    fi;
    return Objectify( RECOG.ProjectiveMatrixFamily(blocks[1])!.type,
                      [ Immutable(blocks), ranges ] );
  end );

InstallGlobalFunction( ProjectiveMatrixByBlocks,
  function(blocks, ranges...)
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

    if Length(ranges) = 0 then
      return ProjectiveMatrixByBlocksNC(blocks);
    fi;
    ranges := ranges[1];
    if ranges <> RECOG.RangesOfBlocks(blocks) then
      ErrorNoReturn("<ranges> must be the ranges of the blocks");
    fi;
    return ProjectiveMatrixByBlocksNC(blocks, ranges);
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

InstallMethod( BlockRanges, [ IsProjectiveMatrixRep ], pm -> pm![2] );

InstallMethod( DiagonalBlocks, [ IsProjectiveMatrixRep ], pm -> pm![1] );

InstallMethod( DiagonalBlock, [ IsProjectiveMatrixRep, IsPosInt ],
  { pm, i } -> pm![1][i] );

# The immutable block diagonal matrix with the diagonal blocks <blocks> at
# the ranges <ranges>.
RECOG.BlockDiagonalMatrix := function(blocks, ranges)
  local F, E, template, d, M, i, k;
  if Length(blocks) = 1 then
    return Immutable(blocks[1]);
  fi;

  # The blocks may be stored over different fields, for example GF(2) and
  # GF(4). The result is stored like a block whose base domain contains
  # those of all blocks, or over their join if there is no such block.
  F := BaseDomain(blocks[1]);
  template := blocks[1];
  for i in [ 2 .. Length(blocks) ] do
    E := BaseDomain(blocks[i]);
    if IsSubset(F, E) then
      continue;
    elif IsSubset(E, F) then
      template := blocks[i];
    else
      template := fail;
      E := GF(Characteristic(F) ^ Lcm(DegreeOverPrimeField(F),
                                      DegreeOverPrimeField(E)));
    fi;
    F := E;
  od;

  d := Last(Last(ranges));
  if template = fail then
    M := NullMat(d, d, F);
  else
    M := ZeroMatrix(d, d, template);
  fi;
  for i in [ 1 .. Length(blocks) ] do
    k := [ 1 .. Length(ranges[i]) ];
    CopySubMatrix(blocks[i], M, k, ranges[i], k, ranges[i]);
  od;
  if template = fail then
    return ImmutableMatrix(F, M);
  fi;
  return MakeImmutable(M);
end;

InstallOtherMethod( Matrix, [ IsProjectiveMatrixRep ],
  pm -> RECOG.BlockDiagonalMatrix(pm![1], pm![2]) );

# The scalar multiple of <x> whose first non-zero entry in the first row is
# one: one representative per class.
RECOG.ProjectiveNormalForm := x -> x[1, PositionNonZeroInRow(x, 1)]^-1 * x;

InstallMethod( NormalFormOfProjectiveMatrix, [ IsProjectiveMatrixRep ],
  pm -> RECOG.BlockDiagonalMatrix(List(pm![1], RECOG.ProjectiveNormalForm),
                                  pm![2]) );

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
    ranges := pm![2];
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
    ranges := pm![2];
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
    ranges := pm![2];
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
# properties already computed for <a>, such as IsOne. They share the ranges
# of <a>, and = on identical objects returns at once.

InstallMethod( \*, IsIdenticalObj,
  [ IsProjectiveMatrixRep, IsProjectiveMatrixRep ],
  function(a, b)
    local x, y, c, i;
    if a![2] <> b![2] then
      RECOG.ProjectiveMatrixMixed();
    fi;
    x := a![1];
    y := b![1];
    c := [];
    for i in [ 1 .. Length(x) ] do
      c[i] := x[i] * y[i];
    od;
    return Objectify( FamilyObj(a)!.type, [ MakeImmutable(c), a![2] ] );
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
    return Objectify( FamilyObj(a)!.type, [ MakeImmutable(c), a![2] ] );
  end );

# Through \^: Inverse of a compressed GF(2) matrix takes 14 times as long
# as ^-1.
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
    if a![2] <> b![2] then
      RECOG.ProjectiveMatrixMixed();
    fi;
    x := a![1];
    y := b![1];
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

InstallMethod( \<, IsIdenticalObj,
  [ IsProjectiveMatrixRep, IsProjectiveMatrixRep ],
  function(a, b)
    if a![2] <> b![2] then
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

# Projective matrices are invertible by construction.
InstallTrueMethod( IsGeneratorsOfMagmaWithInverses,
                   IsProjectiveMatrixCollection );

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

InstallMethod( DimensionOfProjectiveGroup, [ IsProjectiveMatrixGroup ],
  G -> Last(Last(BlockRanges(RECOG.GeneratorsOrOne(G)[1]))) );
