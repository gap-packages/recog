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
#############################################################################

## <#GAPDoc Label="IsProjectiveMatrix">
## <ManSection>
## <Filt Name="IsProjectiveMatrix" Arg="obj" Type="Category"/>
## <Filt Name="IsProjectiveMatrixGroup" Arg="obj"/>
## <Description>
## A projective matrix is an invertible block diagonal matrix of dimension
## <M>d</M> over a finite field, taken modulo the diagonal matrices that are
## scalar on each of its diagonal blocks. The blocks are given by a
## partition of <C>[1..d]</C> into ranges, see <Ref Oper="BlockRanges"/>.
## With a single block, the projective matrices of dimension <M>d</M> over
## <M>GF(q)</M> form <M>PGL(d,q)</M>.
## <P/>
## <Ref Prop="IsOne" BookName="Ref"/>, <C>=</C> and
## <Ref Attr="Order" BookName="Ref"/> are those of this quotient. Products,
## powers and inverses are formed block by block. <C>&lt;</C> is a total
## order, so that lists of projective matrices can be sorted. Comparing or
## multiplying a projective matrix with a matrix, a vector, or a projective
## matrix of another characteristic or with other block ranges is an error.
## <P/>
## <Ref Filt="IsProjectiveMatrixGroup"/> is
## <C>IsProjectiveMatrixCollection and IsGroup</C>. Groups of projective
## matrices can be generated, but <Ref Attr="Size" BookName="Ref"/>,
## membership tests, <C>Random</C> and listing the elements raise errors
## instead of running generic methods, which would enumerate the group.
## </Description>
## </ManSection>
## <#/GAPDoc>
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

## <#GAPDoc Label="ProjectiveMatrix">
## <ManSection>
## <Func Name="ProjectiveMatrix" Arg="M[, ranges]"/>
## <Func Name="ProjectiveMatrixNC" Arg="M[, ranges]"/>
## <Returns>a projective matrix</Returns>
## <Description>
## <A>M</A> must be an invertible <M>d \times d</M> matrix over a finite
## field. Without <A>ranges</A>, the result is <A>M</A> modulo scalar
## matrices. Otherwise <A>ranges</A> must be a partition of <C>[1..d]</C>
## into ranges in increasing order, such as
## <C>[ [ 1 .. 2 ], [ 3 .. 5 ] ]</C>, and <A>M</A> must be block diagonal
## with these blocks; the result is <A>M</A> modulo the diagonal matrices
## that are scalar on each range.
## <P/>
## <Ref Func="ProjectiveMatrixNC"/> checks nothing and ignores the entries
## of <A>M</A> outside the diagonal blocks. Products and comparisons check
## the ranges of their arguments first. That check stops at once if both
## were built with the same immutable list <A>ranges</A>, or both with a
## single block.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "ProjectiveMatrix" );
DeclareGlobalFunction( "ProjectiveMatrixNC" );

## <#GAPDoc Label="ProjectiveMatrixByBlocks">
## <ManSection>
## <Func Name="ProjectiveMatrixByBlocks" Arg="blocks[, ranges]"/>
## <Func Name="ProjectiveMatrixByBlocksNC" Arg="blocks[, ranges]"/>
## <Returns>a projective matrix</Returns>
## <Description>
## <A>blocks</A> must be a non-empty list of invertible square matrices over
## finite fields of one characteristic. The result is the block diagonal
## matrix with these diagonal blocks, in this order, modulo the diagonal
## matrices that are scalar on each block. <A>ranges</A>, if given, must be
## the ranges of the blocks; as for <Ref Func="ProjectiveMatrixNC"/>,
## passing the same immutable list each time makes the check of the ranges
## in products and comparisons cheap.
## <Ref Func="ProjectiveMatrixByBlocksNC"/> checks nothing.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "ProjectiveMatrixByBlocks" );
DeclareGlobalFunction( "ProjectiveMatrixByBlocksNC" );

## <#GAPDoc Label="BlockRanges">
## <ManSection>
## <Oper Name="BlockRanges" Arg="pm"/>
## <Oper Name="DiagonalBlocks" Arg="pm"/>
## <Oper Name="DiagonalBlock" Arg="pm, i"/>
## <Meth Name="Matrix" Arg="pm" Label="for a projective matrix"/>
## <Oper Name="NormalFormOfProjectiveMatrix" Arg="pm"/>
## <Description>
## A projective matrix gives no access to its entries, which depend on the
## representative. Instead, <Ref Oper="BlockRanges"/> returns the ranges of
## the diagonal blocks of <A>pm</A>, <Ref Oper="DiagonalBlocks"/> a list
## with a representative of each diagonal block,
## <Ref Oper="DiagonalBlock"/> the <A>i</A>-th of them, and
## <Ref Meth="Matrix" Label="for a projective matrix"/> the block diagonal
## matrix with these blocks. Each block is defined only up to a scalar, and
## arithmetic does not normalise it.
## <P/>
## <Ref Oper="NormalFormOfProjectiveMatrix"/> returns the block diagonal
## matrix whose blocks are scaled so that the first non-zero entry in the
## first row of each block is one. Two projective matrices with the same
## ranges are equal if and only if their normal forms are. If some
## representative of <A>pm</A> is defined over a field, then so is the
## normal form.
## <P/>
## All these matrices are immutable.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareOperation( "BlockRanges", [ IsProjectiveMatrix ] );
DeclareOperation( "DiagonalBlocks", [ IsProjectiveMatrix ] );
DeclareOperation( "DiagonalBlock", [ IsProjectiveMatrix, IsPosInt ] );
DeclareOperation( "NormalFormOfProjectiveMatrix", [ IsProjectiveMatrix ] );

## <#GAPDoc Label="FieldOfProjectiveGroup">
## <ManSection>
## <Attr Name="FieldOfProjectiveGroup" Arg="G"/>
## <Attr Name="DimensionOfProjectiveGroup" Arg="G"/>
## <Description>
## For a group <A>G</A> of projective matrices,
## <Ref Attr="FieldOfProjectiveGroup"/> returns the field generated by the
## entries of the representatives of its generators, see
## <Ref Meth="Matrix" Label="for a projective matrix"/>; it depends on these
## representatives. <Ref Attr="DimensionOfProjectiveGroup"/> returns the
## dimension of its elements.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "FieldOfProjectiveGroup", IsProjectiveMatrixGroup );
DeclareAttribute( "DimensionOfProjectiveGroup", IsProjectiveMatrixGroup );
