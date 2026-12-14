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
##  Projective matrices, experimental; see issue #82.
##
##  A projective matrix wraps an invertible square matrix <M> over a finite
##  field and a *scalar structure*: a partition of [1..d] into contiguous
##  blocks. It stands for <M> modulo the block scalar matrices, the diagonal
##  matrices that are constant on each block; <M> must be block diagonal. A
##  single block gives PGL(d,q).
##
##  IsOne, = and Order are those of the quotient. Entries are not accessible:
##  DiagonalBlocks(<pm>) returns representatives of the blocks, Matrix(<pm>)
##  their block diagonal matrix.
##
#############################################################################

DeclareCategory( "IsProjectiveMatrix",
    IsMultiplicativeElementWithInverse and IsAssociativeElement );
DeclareCategoryCollections( "IsProjectiveMatrix" );

# Slot 1 is the immutable list of diagonal blocks, as arithmetic returned
# them: normalising scalars costs more than a product at small dimension.
# Slot 2 is the immutable list of ranges.
DeclareRepresentation( "IsProjectiveMatrixRep",
    IsProjectiveMatrix and IsPositionalObjectRep );

# ProjectiveMatrix( <M>[, <blocks>] )
DeclareGlobalFunction( "ProjectiveMatrix" );
# Elements built with one immutable <blocks> share it, so that comparing
# their structures stops at identity.
DeclareGlobalFunction( "ProjectiveMatrixNC" );

DeclareOperation( "ScalarBlocks", [ IsProjectiveMatrix ] );
DeclareOperation( "DiagonalBlocks", [ IsProjectiveMatrix ] );
