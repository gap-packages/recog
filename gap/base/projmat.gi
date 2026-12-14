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

InstallGlobalFunction( ProjectiveMatrixNC,
  function(M, blocks...)
    local fam, diag;
    if Length(blocks) = 0 then
      blocks := [ [ 1 .. NrRows(M) ] ];
    else
      blocks := blocks[1];
    fi;
    # Characteristic(M) goes through BaseDomain, which scans all entries of
    # a plain list matrix.
    fam := GET_FROM_SORTED_CACHE(RECOG.ProjectiveMatrixFamilies,
               Characteristic(M[1,1]), RECOG.NewProjectiveMatrixFamily);
    if Length(blocks) = 1 then
      # The block is all of <M>: Immutable returns an immutable <M> itself,
      # where ExtractSubMatrix would copy it.
      diag := [ Immutable(M) ];
    else
      diag := List(blocks, b -> ExtractSubMatrix(M, b, b));
    fi;
    return Objectify( fam!.type, [ MakeImmutable(diag), Immutable(blocks) ] );
  end );

InstallGlobalFunction( ProjectiveMatrix,
  function(M, blocks...)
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

    if Length(blocks) = 0 then
      return ProjectiveMatrixNC(M);
    fi;
    blocks := blocks[1];
    if not (IsList(blocks) and ForAll(blocks, b -> IsList(b) and
            not IsEmpty(b) and b = [ b[1] .. Last(b) ])
            and Concatenation(blocks) = [ 1 .. d ]) then
      ErrorNoReturn("<blocks> must be a partition of [1..", d,
                    "] into ranges, in order");
    fi;
    blocks := List(blocks, b -> [ b[1] .. Last(b) ]);
    for b in blocks do
      for i in b do
        if PositionNonZeroInRow(M, i) < b[1] or
           PositionNonZeroInRow(M, i, Last(b)) <= d then
          ErrorNoReturn("<M> must be block diagonal with respect to <blocks>");
        fi;
      od;
    od;
    return ProjectiveMatrixNC(M, blocks);
  end );

InstallMethod( BlockRanges, [ IsProjectiveMatrixRep ], pm -> pm![2] );

InstallMethod( DiagonalBlocks, [ IsProjectiveMatrixRep ], pm -> pm![1] );

# Elements with memory get IsProjectiveMatrix from their family, but not the
# representation.
InstallMethod( BlockRanges,
  [ IsProjectiveMatrix and IsObjWithMemory ],
  m -> BlockRanges(StripMemory(m)) );

InstallMethod( DiagonalBlocks,
  [ IsProjectiveMatrix and IsObjWithMemory ],
  m -> DiagonalBlocks(StripMemory(m)) );

InstallOtherMethod( Matrix,
  [ IsProjectiveMatrix and IsObjWithMemory ],
  m -> Matrix(StripMemory(m)) );

InstallOtherMethod( Matrix,
  [ IsProjectiveMatrixRep ],
  function(pm)
    local blocks, ranges, d, M, i, k;
    blocks := pm![1];
    if Length(blocks) = 1 then
      return blocks[1];
    fi;
    ranges := pm![2];
    d := Last(Last(ranges));
    M := ZeroMatrix(d, d, blocks[1]);
    for i in [ 1 .. Length(blocks) ] do
      k := [ 1 .. Length(ranges[i]) ];
      CopySubMatrix(blocks[i], M, k, ranges[i], k, ranges[i]);
    od;
    return MakeImmutable(M);
  end );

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

# The scalar multiple of <x> whose first non-zero entry in the first row is
# one: one representative per class, for a total order.
RECOG.ProjectiveNormalForm := x -> x[1, PositionNonZeroInRow(x, 1)]^-1 * x;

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
