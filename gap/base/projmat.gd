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
##  A projective matrix wraps an invertible block diagonal matrix <M> over a
##  finite field, together with the ranges of its diagonal blocks: a
##  partition of [1..d] into ranges, such as [ [1..3], [4..5] ]. It stands
##  for <M> modulo the diagonal matrices that are scalar on each range. The
##  single range [ [1..d] ] gives PGL(d,q).
##
##  IsOne, = and Order are those of the quotient. Entries depend on the
##  representative, so there is no access to them; instead
##  - BlockRanges(<pm>) returns the ranges,
##  - DiagonalBlocks(<pm>) the diagonal blocks of a representative, one
##    matrix per range, each defined up to a scalar,
##  - Matrix(<pm>) the block diagonal matrix of these blocks.
##
#############################################################################

DeclareCategory( "IsProjectiveMatrix",
    IsMultiplicativeElementWithInverse and IsAssociativeElement );
DeclareCategoryCollections( "IsProjectiveMatrix" );
DeclareSynonym( "IsProjectiveMatrixGroup",
    IsProjectiveMatrixCollection and IsGroup );

# Slot 1 is the immutable list of diagonal blocks, as arithmetic returned
# them: normalising scalars costs more than a product at small dimension.
# Slot 2 is the immutable list of ranges.
DeclareRepresentation( "IsProjectiveMatrixRep",
    IsProjectiveMatrix and IsPositionalObjectRep );

# ProjectiveMatrix( <M>[, <blocks>] )
DeclareGlobalFunction( "ProjectiveMatrix" );
# Elements built with one immutable <blocks> share it, so that comparing
# their ranges stops at identity.
DeclareGlobalFunction( "ProjectiveMatrixNC" );

DeclareOperation( "BlockRanges", [ IsProjectiveMatrix ] );
DeclareOperation( "DiagonalBlocks", [ IsProjectiveMatrix ] );
