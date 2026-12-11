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
##  Declaration stuff for generic recognition.
##
#############################################################################

# The category:
DeclareCategory( "IsRecogNode", IsObject );
DeclareObsoleteSynonym( "IsRecognitionNode", "IsRecogNode" );
# The family:
BindGlobal( "RecogNodeFamily",
  NewFamily("RecogNodeFamily", IsRecogNode));
DeclareObsoleteSynonym( "RecognitionInfoFamily", "RecogNodeFamily" );
# The type:
BindGlobal( "RecogNodeType",
  NewType(RecogNodeFamily, IsRecogNode and IsAttributeStoringRep));

## <#GAPDoc Label="RecogNode">
## <ManSection>
## <Oper Name="RecogNode" Arg="H[, projective][, r]"/>
## <Returns>a recognition node.</Returns>
## <Description>
## Create an <Ref Filt="IsRecogNode"/> object <C>node</C> representing the
## group <A>H</A>.
## The optional boolean <A>projective</A> defaults to false and specifies,
## in the case that <A>H</A> is a matrix group, whether <A>H</A> is to be
## interpreted as a projective group, that is modulo a central subgroup: its
## scalar matrices, or more at nodes recognised by
## <Ref Subsect="BlocksModScalars" Style="Text"/>, see Section
## <Ref Sect="rirecord"/>.
## If so, we call <C>node</C> projective; the value is stored in the
## component <C>node!.projective</C>.
## The optional record <A>r</A> defaults to an empty record and is used to
## initialize the returned <C>node</C>.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareOperation( "RecogNode", [ IsGroup, IsBool, IsRecord ]);

# The info class:
DeclareInfoClass( "InfoRecog" );
SetInfoLevel(InfoRecog,1);

SetInfoLevel(InfoSLP,0);

# A place for package-local functions:
BindGlobal( "RECOG", rec() );

# Some properties and attributes of the recognition nodes:

## <#GAPDoc Label="IsLeaf">
## <ManSection>
## <Filt Name="IsLeaf" Type="Flag"/>
## <Description>
## This flag indicates, whether or not a recognition node represents a leaf
## in the recognition tree. If it is not set, one finds at least one of
## the attributes <Ref Attr="ImageRecogNode"/> and <Ref Attr="KernelRecogNode"/> set for
## the corresponding node. This flag is normally reset and has to be set
## by a find homomorphism method to indicate a leaf.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareFilter( "IsLeaf" );

## <#GAPDoc Label="IsReady">
## <ManSection>
## <Filt Name="IsReady" Type="Flag"/>
## <Description>
## This flag is set for a <Ref Filt="IsRecogNode"/> object <C>node</C> by <Ref
## Func="RecogniseGeneric"/>, if recognition of the <E>subtree</E> rooted in
## <C>node</C> finished successfully.
## Recognition of a node is considered successful, if two conditions hold.
## First, the call of <Ref Func="CallMethods"/> for this node reports
## <K>Success</K>, that is a method from the respective method database (see
## Section <Ref Sect="methoddatabases"/>) was successful.
## Secondly, the construction of the kernel generators was successful.
## <P/>
## Thus, if the <Ref Filt="IsReady"/> flag is set, this does not necessarily
## mean, that the result of the recognition procedure was verified and proven
## to be mathematically correct!
## <P/>
## In particular, any computations using the data structure set up by the
## recognition procedure, like <Ref Oper="Size"/> and membership testing via
## <Ref Oper="\in"/>, will error if <Ref Filt="IsReady"/> is not set.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareFilter( "IsReady" );

## <#GAPDoc Label="Grp">
## <ManSection>
## <Attr Name="Grp" Arg="ri"/>
## <Description>
## The value of this attribute is the group whose quotient the recognition
## node <A>ri</A> recognises, see Section
## <Ref Sect="rirecord"/>. Unless <A>ri</A> is projective, this quotient is
## <C>Grp(<A>ri</A>)</C> itself. This attribute is always present during
## recognition and after completion. Note that the generators of the group
## object stored here always have a memory attached to them, such that
## elements that are generated from them remember, how they were acquired.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "Grp", IsRecogNode, "mutable" );

## <#GAPDoc Label="Homom">
## <ManSection>
## <Attr Name="Homom" Arg="ri"/>
## <Description>
##     The value of this attribute is the homomorphism that was found for the
##     recognition node <A>ri</A>, as a &GAP; mapping from
##     <C>Grp(<A>ri</A>)</C> to <C>Grp</C> of the image node. It must induce
##     a homomorphism from the group of <A>ri</A>, a quotient of
##     <C>Grp(<A>ri</A>)</C>, to the group of the image node, see Section
##     <Ref Sect="rirecord"/>. The mapping on <C>Grp(<A>ri</A>)</C> need not
##     be a homomorphism itself: the image of a product may differ from the
##     product of the images by an element that the image node divides out,
##     for example by a scalar factor for
##     <Ref Subsect="Subfield" Style="Text"/>. It is set by a find
##     homomorphism method that succeeded to find a homomorphism (or
##     isomorphism). It does not have to be set
##     in leaf nodes of the recognition tree.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "Homom", IsRecogNode, "mutable" );

## <#GAPDoc Label="NiceGens">
## <ManSection>
## <Attr Name="NiceGens" Arg="ri"/>
## <Description>
##     The value of this attribute must be set for all nodes and contains
##     the nice generators. The <Ref Func="SLPforElement"/> function of the
##     node will write its straight line program in terms of these nice
##     generators. They are elements of <C>Grp(<A>ri</A>)</C> and stand for
##     their images in the group of <A>ri</A>, see Section
##     <Ref Sect="rirecord"/>. For leaf nodes, the find homomorphism method
##     is responsible to set the value of <Ref Attr="NiceGens"/>. By default,
##     the original generators of the group at this node are taken. For a
##     homomorphism
##     (or isomorphism), the <Ref Attr="NiceGens"/> will be the concatenation
##     of preimages of the <Ref Attr="NiceGens"/> of the image
##     (see <Ref Attr="pregensfac"/>) and
##     the <Ref Attr="NiceGens"/> of the kernel. A find homomorphism method
##     does not have to set <Ref Attr="NiceGens"/> if it finds a homomorphism.
##     Note however, that such a find homomorphism method has to ensure somehow,
##     that preimages of the <Ref Attr="NiceGens"/> of the image
##     can be acquired. See <Ref Attr="calcnicegens"/>, <Ref Func="CalcNiceGens"/>
##     and <Ref Attr="slptonice"/>
##     for instructions.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "NiceGens", IsRecogNode, "mutable" );

## <#GAPDoc Label="ImageRecogNode">
## <ManSection>
## <Attr Name="ImageRecogNode" Arg="ri"/>
## <Description>
##     The value of this attribute is the recognition node of the
##     image of the homomorphism <Ref Attr="Homom"/> of the recognition node
##     <A>ri</A>. It is set by the generic
##     recursive procedure after a find homomorphism method has succeeded
##     to find a homomorphism (or isomorphism). It does not have to be set
##     in leaf nodes of the recognition tree. This attribute value provides
##     the link to the <Q>image</Q> subtree of the recognition tree.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "ImageRecogNode", IsRecogNode, "mutable" );
DeclareObsoleteSynonymAttr( "RIFac", "ImageRecogNode" );

## <#GAPDoc Label="KernelRecogNode">
## <ManSection>
## <Attr Name="KernelRecogNode" Arg="ri"/>
## <Description>
##     The value of this attribute is the recognition node of the
##     kernel of the homomorphism that <Ref Attr="Homom"/> induces on the
##     group of the recognition node <A>ri</A>. It is set by the generic
##     recursive procedure after a find homomorphism method has succeeded
##     to find a homomorphism (or isomorphism). It does not have to be set
##     in leaf nodes of the recognition tree or if the homomorphism is known to
##     be an isomorphism. In the latter case the value of the attribute is
##     set to <K>fail</K>. This attribute value provides the link to the
##     <Q>kernel</Q> subtree of the recognition tree.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "KernelRecogNode", IsRecogNode, "mutable" );
DeclareObsoleteSynonymAttr( "RIKer", "KernelRecogNode" );

## <#GAPDoc Label="ParentRecogNode">
## <ManSection>
## <Attr Name="ParentRecogNode" Arg="ri"/>
## <Description>
##     The value of this attribute is the recognition node of the
##     parent of this node in the recognition tree. The top node does not
##     have this attribute set.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "ParentRecogNode", IsRecogNode, "mutable" );
DeclareObsoleteSynonymAttr( "RIParent", "ParentRecogNode", 1 );

## <#GAPDoc Label="StdPresentation">
## <ManSection>
## <Attr Name="StdPresentation" Arg="ri"/>
## <Description>
##     The value of this attribute is an <A>FpGroup</A> <A>P</A> such that the following
##     holds: The map which maps the generators of <A>P</A> to the nice generators
##     of <A>ri</A> (in the order prescribed by <A>GeneratorsOfGroup(P)</A>
##     and <A>NiceGens(ri)</A>, respectively) induces an isomorphism from <A>P</A>
##     to the group of <A>ri</A>, see Section <Ref Sect="rirecord"/>.
##     In particular, <A>GeneratorsOfGroup(P)</A> and <A>NiceGens(ri)</A>
##     have the same size.
##     This is still work in progress, and details of the implementation may change.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "StdPresentation", IsRecogNode, "mutable" );

## <#GAPDoc Label="RelationsSLP">
## <ManSection>
## <Attr Name="RelationsSLP" Arg="ri"/>
## <Description>
##     The value of this attribute is an SLP <A>slp</A> such that the following
##     holds: For <A>F := FreeGroup(NrInputsOfStraightLineProgram(slp))</A>
##     and <A>rels := ResultOfStraightLineProgram(slp, GeneratorsOfGroup(F))</A>,
##     we have <A>StdPresentation(ri) = F / rels</A>.
##     This is still work in progress, and details of the implementation may change.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "RelationsSLP", IsRecogNode, "mutable" );

## <#GAPDoc Label="CalcStdPresentation">
## <ManSection>
## <Attr Name="CalcStdPresentation" Arg="ri"/>
## <Description>
##     The value of this attribute is a function which takes the recognition node
##     <A>ri</A> as the first and only argument. Calling this function ensures that
##     <A>StdPresentation</A> of <A>ri</A> is set. Hence it is usually called as follows:
##     <Listing>
##         CalcStdPresentation(ri)(ri);
##     </Listing>
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "CalcStdPresentation", IsRecogNode, "mutable" );

## <#GAPDoc Label="CalcRelationsSLP">
## <ManSection>
## <Attr Name="CalcRelationsSLP" Arg="ri"/>
## <Description>
##     The value of this attribute is a function which takes the recognition node
##     <A>ri</A> as the first and only argument. Calling this function ensures that
##     <A>RelationsSLP</A> of <A>ri</A> is set. Hence it is usually called as follows:
##     <Listing>
##         CalcRelationsSLP(ri)(ri);
##     </Listing>
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "CalcRelationsSLP", IsRecogNode, "mutable" );

## <#GAPDoc Label="IsCorrect">
## <ManSection>
## <Prop Name="IsCorrect" Arg="ri"/>
## <Description>
## The recognition procedure may with a small probability produce recognition trees
## that are not correct.
## For this reason, it is possible to verify that a recognition tree
## is mathematically correct by calling <C>IsCorrect</C>.
## However, this is in general expensive.
## <P/>
## A value <K>true</K> of <C>IsCorrect(<A>ri</A>)</C> signifies that the subtree rooted at <A>ri</A>
## has been verified to be correct.
## A value of <K>false</K> signifies that there was an attempt of verification,
## but that this verification resulted in a proof that the subtree rooted at <A>ri</A>
## is incorrect.
## <P/>
## Here correctness of a subtree means the following: If <C>ri2</C> is a node in
## this subtree, <M>H</M> is the group of <A>ri2</A> (see Section
## <Ref Sect="rirecord"/>) and <A>riKer</A> is the left child of <A>ri2</A>,
## then the group of <A>riKer</A> (or rather, its embedding into <M>H</M>)
## equals the kernel of the homomorphism from <M>H</M> to the group of
## the right child of <A>ri2</A>.
## Without verification, the group of <A>riKer</A> may be smaller than the kernel.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareProperty( "IsCorrect", IsRecogNode );

DeclareProperty( "IsRecogInfoForSimpleGroup", IsRecogNode );
DeclareProperty( "IsRecogInfoForAlmostSimpleGroup", IsRecogNode );
InstallTrueMethod( IsRecogInfoForAlmostSimpleGroup, IsRecogInfoForSimpleGroup );

## <#GAPDoc Label="LeafData">
## <ManSection>
## <Attr Name="LeafData" Arg="ri"/>
## <Description>
##     For a leaf node <A>ri</A>, the value of this attribute is a record
##     describing the isomorphism type of the group of <A>ri</A>, see
##     Section <Ref Sect="rirecord"/>. A method that makes <A>ri</A> a leaf
##     should set it. A leaf without it gets a record of type
##     <C>"unknown"</C>.
##     The record has the following components.
##     <List>
##     <Mark><C>type</C></Mark>
##     <Item>
##         one of the strings <C>"soluble"</C>, <C>"simple"</C> (nonabelian
##         simple), <C>"quasisimple"</C> (perfect with simple central
##         quotient), <C>"almostsimple"</C> (properly between a nonabelian
##         simple group and its automorphism group) and <C>"unknown"</C>.
##     </Item>
##     <Mark><C>factors</C></Mark>
##     <Item>
##         the composition factors of the group in ascending order, so
##         <C>factors[1]</C> is a subnormal subgroup, as records described
##         below. For type <C>"unknown"</C>, and for soluble leaves with a
##         pcgs, this component is unbound until
##         <Ref Func="CompositionFactorsOfRecogNode"/> has computed it.
##     </Item>
##     <Mark><C>proven</C></Mark>
##     <Item>
##         <K>false</K> if <C>type</C> and <C>factors</C> come from a Monte
##         Carlo algorithm that names the group, otherwise <K>true</K>. In
##         the latter case they are correct if the leaf is, that is, if
##         <C>Size(<A>ri</A>)</C> and <Ref Func="SLPforElement"/> are.
##     </Item>
##     <Mark><C>nicegens</C></Mark>
##     <Item>
##         a string saying what kind of generators
##         <C>NiceGens(<A>ri</A>)</C> are, if known:
##         <C>"pcgs"</C> (see the next item),
##         <C>"strong"</C> (a strong generating set of a stabiliser chain),
##         <C>"SnAn"</C> (the generators of the presentations of
##         <M>S_n</M> and <M>A_n</M> used by <Ref Attr="StdPresentation"/>),
##         <C>"SL"</C> (the standard generators of <M>SL(d,q)</M> of
##         <Ref Subsect="ClassicalNatural" Style="Text"/>, in some basis
##         and up to scalars) or
##         <C>"SLCR"</C> (the generators found by the black-box
##         constructive recognition of <M>SL(d,q)</M>).
##     </Item>
##     <Mark><C>pcgs</C>, <C>relativeOrders</C></Mark>
##     <Item>
##         only for some soluble leaves: the nice generators at the
##         positions <C>pcgs</C> form a polycyclic generating sequence with
##         the given relative orders, which need not be primes. The other
##         nice generators are trivial.
##     </Item>
##     </List>
##     A composition factor is a record with the components <C>series</C>,
##     <C>parameter</C>, <C>order</C> and <C>name</C>. The first two follow
##     the &GAP; function <C>ClassicalIsomorphismTypeFiniteSimpleGroup</C>:
##     <C>"Z"</C> with <C>[p]</C> for a cyclic group of prime order;
##     <C>"A"</C> with <C>[n]</C>;
##     <C>"L"</C>, <C>"U"</C>, <C>"S"</C>, <C>"O"</C>, <C>"O+"</C>,
##     <C>"O-"</C> with <C>[d,q]</C> for the simple classical groups of
##     dimension <M>d</M>, where <M>U_d(q)</M> is defined over the field
##     with <M>q^2</M> elements;
##     <C>"G"</C>, <C>"F"</C>, <C>"E"</C>, <C>"2E"</C>, <C>"3D"</C> with
##     <C>[n,q]</C>;
##     <C>"Sz"</C>, <C>"2F"</C>, <C>"2G"</C> with <C>[q]</C>, where
##     <C>"2F"</C> with <C>[2]</C> is the Tits group;
##     <C>"Spor"</C> with <C>[name]</C>, the name as in the ATLAS of
##     Finite Groups.
##     A group with several such descriptions gets one of them: an
##     alternating one if there is one, else a linear, symplectic,
##     unitary or orthogonal one, in this order, and of the smallest
##     dimension. For example <M>L_2(9)</M> is <M>A_6</M>, <M>L_3(2)</M> is
##     <M>L_2(7)</M> and <M>U_4(2)</M> is <M>S_4(3)</M>.
##     The component <C>name</C> is a string for display.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "LeafData", IsRecogNode, "mutable" );

## <#GAPDoc Label="pregensfac">
## <ManSection>
## <Attr Name="pregensfac" Arg="ri"/>
## <Description>
##     The value of this attribute is only set for homomorphism nodes. In that
##     case it contains preimages of the nice generators in the image. This
##     attribute is set automatically by the generic recursive recognition
##     function using the mechanism described with the attribute
##     <Ref Attr="calcnicegens"/> below. A find homomorphism method does not have
##     to touch this attribute.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "pregensfac", IsRecogNode, "mutable" );
DeclareAttribute( "validatehomominput", IsRecogNode);

## <#GAPDoc Label="calcnicegens">
## <ManSection>
## <Attr Name="calcnicegens" Arg="ri"/>
## <Description>
##     To make the recursion work, we have to acquire preimages of the
##     nice generators in images under the homomorphism found. But we want to
##     keep the information, how the nice generators were found, locally at the
##     node where they were found. This attribute solves this problem of
##     acquiring preimages in the following way: Its value must be a function,
##     taking the recognition node <A>ri</A> as first argument, and a list
##     <A>origgens</A> of preimages of the original generators of the current
##     node, and has to return corresponding preimages of the nice generators.
##     Usually this task can be done by storing a straight line program writing
##     the nice generators in terms of the original generators and executing
##     this with inputs <A>origgens</A>. Therefore the default value of
##     this attribute is the function <Ref Func="CalcNiceGensGeneric"/>
##     described below.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "calcnicegens", IsRecogNode, "mutable" );

## <#GAPDoc Label="slptonice">
## <ManSection>
## <Attr Name="slptonice" Arg="ri"/>
## <Description>
##     As described above, the value, if set, must be a straight line program
##     expressing the nice generators at this node in terms of the original
##     generators. This is for leaf nodes, that choose to use the default
##     function <Ref Func="CalcNiceGensGeneric"/> installed in the
##     <Ref Attr="calcnicegens"/> attribute.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "slptonice", IsRecogNode, "mutable" );

## <#GAPDoc Label="fhmethsel">
## <ManSection>
## <Attr Name="fhmethsel" Arg="ri"/>
## <Description>
##     The value of this attribute is the record returned by the method
##     selection (see Section <Ref Sect="howcalled"/>) after it ran to
##     find a homomorphism (or isomorphism). It is there to be able to see
##     which methods were tried until the recognition of the node was
##     completed.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "fhmethsel", IsRecogNode, "mutable" );      # TODO: rename?

## <#GAPDoc Label="methodsforimage">
## <ManSection>
## <Attr Name="methodsforimage" Arg="ri"/>
## <Description>
##     This attribute is initialised at the beginning of the recursive
##     recognition function with the database of find homomorphism methods
##     that was used to recognise the group corresponding to the
##     recognition node <A>ri</A>. If the found homomorphism
##     changes the representation of the group (going for example from
##     a matrix group to a permutation group), the find homomorphism method
##     can report this by exchanging the database of find homomorphism methods
##     to be used in the recognition of the image of the homomorphism by
##     setting the value of this attribute to something different. It lies
##     in the responsibility of the find homomorphism method to do so,
##     if the representation changes through the homomorphism.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "methodsforimage", IsRecogNode, "mutable" ); # rename to MethodsDBForFactor
DeclareObsoleteSynonymAttr( "methodsforfactor", "methodsforimage", 1 );

## <#GAPDoc Label="slpforelement">
## <ManSection>
## <Attr Name="slpforelement" Arg="ri"/>
## <Description>
##     After the recognition phase is completed for the node <A>ri</A>, we
##     are by definition able to write arbitrary elements in the group of
##     this node as a straight line program (SLP) in terms of the nice
##     generators stored in <Ref Attr="NiceGens"/>. Evaluated on them, the SLP
##     yields an element in the same coset as the given one, see Section
##     <Ref Sect="rirecord"/>.
##     This attribute value is a function taking the node <A>ri</A> and a
##     group element as its arguments and returning the above mentioned
##     straight line program. For the case that a find homomorphism method
##     succeeds in finding a homomorphism, the generic recursive function
##     sets this attribute to the function <Ref Func="SLPforElementGeneric"/>
##     which does the job for the generic homomorphism situation. In all other
##     cases the successful find homomorphism method has to set this attribute
##     to a function doing the job. The find homomorphism method is free to
##     store additional data in the recognition node or the group
##     object such that the <Ref Func="SLPforElement"/> function can work.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareAttribute( "slpforelement", IsRecogNode, "mutable" );
# Here we collect generators of the kernel:
DeclareAttribute( "gensN", IsRecogNode, "mutable" );      # TODO: rename?
# The following holds a method, described by a record, to find generators
# of the kernel:
DeclareAttribute( "findgensNmeth", IsRecogNode, "mutable" );
# Here is one slp to make all the gensN:
DeclareAttribute( "gensNslp", IsRecogNode, "mutable" );
# Do we have to do an immediate verification of the kernel?
DeclareAttribute( "immediateverification", IsRecogNode, "mutable" );
# Used to transport information about the group down to the kernel:
DeclareAttribute( "InitialDataForKernelRecogNode", IsRecogNode, "mutable" );
DeclareObsoleteSynonymAttr( "forkernel", "InitialDataForKernelRecogNode", 1 );
# Used to transport information about the group down to the image:
DeclareAttribute( "InitialDataForImageRecogNode", IsRecogNode, "mutable" );
DeclareObsoleteSynonymAttr( "forfactor", "InitialDataForImageRecogNode", 1 );
# Used to check whether group elements are equal to one after recognition:
DeclareAttribute( "isone", IsRecogNode, "mutable" );
# Used to compare group elements after recognition:
DeclareAttribute( "isequal", IsRecogNode, "mutable" );
# Used to compute order of group elements after recognition:
DeclareAttribute( "OrderFunc", IsRecogNode, "mutable" );
# Used to check whether two group elements commute:
DeclareAttribute( "docommute", IsRecogNode, "mutable" );


#############################################################################
# Some variables to hold databases of methods and such things:
#############################################################################

## <#GAPDoc Label="FindHomMethodsPerm">
## <ManSection>
## <Var Name="FindHomMethodsPerm"/>
## <Description>
## Stores recog methods for permutation groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "FindHomMethodsPerm", rec() );

## <#GAPDoc Label="SLPforElementFuncsPerm">
## <ManSection>
## <Var Name="SLPforElementFuncsPerm"/>
## <Description>
## Stores the SLP functions for permutation groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "SLPforElementFuncsPerm", rec() );

## <#GAPDoc Label="FindHomDbPerm">
## <ManSection>
## <Var Name="FindHomDbPerm"/>
## <Description>
## The method database for permutation groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "FindHomDbPerm", [] );

## <#GAPDoc Label="FindHomMethodsMatrix">
## <ManSection>
## <Var Name="FindHomMethodsMatrix"/>
## <Description>
## Stores recog methods for matrix groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "FindHomMethodsMatrix", rec() );

## <#GAPDoc Label="SLPforElementFuncsMatrix">
## <ManSection>
## <Var Name="SLPforElementFuncsMatrix"/>
## <Description>
## Stores the SLP functions for matrix groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "SLPforElementFuncsMatrix", rec() );

## <#GAPDoc Label="FindHomDbMatrix">
## <ManSection>
## <Var Name="FindHomDbMatrix"/>
## <Description>
## The method database for matrix groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "FindHomDbMatrix", [] );

## <#GAPDoc Label="FindHomMethodsProjective">
## <ManSection>
## <Var Name="FindHomMethodsProjective"/>
## <Description>
## Stores recog methods for projective groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "FindHomMethodsProjective", rec() );

## <#GAPDoc Label="SLPforElementFuncsProjective">
## <ManSection>
## <Var Name="SLPforElementFuncsProjective"/>
## <Description>
## Stores the SLP functions for projective groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "SLPforElementFuncsProjective", rec() );

## <#GAPDoc Label="FindHomDbProjective">
## <ManSection>
## <Var Name="FindHomDbProjective"/>
## <Description>
## The method database for projective matrix groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "FindHomDbProjective", [] );

## <#GAPDoc Label="FindHomMethodsGeneric">
## <ManSection>
## <Var Name="FindHomMethodsGeneric"/>
## <Description>
##     In this global record the functions that are methods for finding
##     homomorphisms for generic group recognition are stored. We
##     collect them all in this record such that we do not use up too many
##     global variable names.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "FindHomMethodsGeneric", rec() );

## <#GAPDoc Label="SLPforElementFuncsGeneric">
## <ManSection>
## <Var Name="SLPforElementFuncsGeneric"/>
## <Description>
## Stores the SLP functions for generic groups.
## </Description>
## </ManSection>
## <#/GAPDoc>
BindGlobal( "SLPforElementFuncsGeneric", rec() );


# Our global functions for the main recursion:

## <#GAPDoc Label="RecognisePermGroup">
## <ManSection>
## <Func Name="RecognisePermGroup" Arg="H"/>
## <Func Name="RecognizePermGroup" Arg="H"/>
## <Returns><K>fail</K> for failure or a recognition node.</Returns>
## <Description>
## <A>H</A> must be a &GAP; permutation group object. This function calls
## <Ref Func="RecogniseGeneric"/> with the method database used for
## permutation groups, which is stored in the global variable
## <Ref Var="FindHomDbPerm"/>, and no prior knowledge.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "RecognisePermGroup" );
DeclareSynonym("RecognizePermGroup", RecognisePermGroup);

## <#GAPDoc Label="RecogniseMatrixGroup">
## <ManSection>
## <Func Name="RecogniseMatrixGroup" Arg="H"/>
## <Func Name="RecognizeMatrixGroup" Arg="H"/>
## <Returns><K>fail</K> for failure or a recognition node.</Returns>
## <Description>
## <A>H</A> must be a &GAP; matrix group object over a finite field. This function calls
## <Ref Func="RecogniseGeneric"/> with the method database used for
## matrix groups, which is stored in the global variable
## <Ref Var="FindHomDbMatrix"/>, and no prior knowledge.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "RecogniseMatrixGroup" );
DeclareSynonym("RecognizeMatrixGroup", RecogniseMatrixGroup);

## <#GAPDoc Label="RecogniseProjectiveGroup">
## <ManSection>
## <Func Name="RecogniseProjectiveGroup" Arg="H"/>
## <Func Name="RecognizeProjectiveGroup" Arg="H"/>
## <Returns><K>fail</K> for failure or a recognition node.</Returns>
## <Description>
## <A>H</A> must be a &GAP; matrix group object over a finite field. Since as of now no
## actual projective groups are implemented in the &GAP; library we use
## matrix groups instead. The recognition will however view the group as
## the projective group, i.e. the matrix group modulo its scalar
## matrices. This function calls
## <Ref Func="RecogniseGeneric"/> with the method database used for
## projective groups, which is stored in the global variable
## <Ref Var="FindHomDbProjective"/>, and no prior knowledge.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "RecogniseProjectiveGroup" );
DeclareSynonym("RecognizeProjectiveGroup", RecogniseProjectiveGroup);

## <#GAPDoc Label="RecogniseGroup">
## <ManSection>
## <Func Name="RecogniseGroup" Arg="H"/>
## <Func Name="RecognizeGroup" Arg="H"/>
## <Returns><K>fail</K> for failure or a recognition node.</Returns>
## <Description>
##     <A>H</A> must be a &GAP; group object. This function automatically
##     dispatches to one of the two functions
##     <Ref Func="RecognisePermGroup"/>, or <Ref Func="RecogniseMatrixGroup"/>,
##     according to the type of the group <A>H</A>.
##     Note that since currently there is no implementation of projective
##     groups in the &GAP; library, one cannot recognise a matrix group
##     <A>H</A> as a projective group using this function.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "RecogniseGroup" );
DeclareSynonym("RecognizeGroup", RecogniseGroup);

## <#GAPDoc Label="RecogniseGeneric">
## <ManSection>
## <Func Name="RecogniseGeneric" Arg="H, methoddb, depthString, knowledge"/>
## <Func Name="RecognizeGeneric" Arg="H, methoddb, depthString, knowledge"/>
## <Returns><K>fail</K> for failure or a recognition node.</Returns>
## <Description>
##     <A>H</A> must be a &GAP; group object, <A>methoddb</A> must be a
##     method database in the sense of Section <Ref Sect="methoddatabases"/>
##     containing <C>FindHomomorphism</C> methods in the sense of Section
##     <Ref Sect="findhomo"/>. <A>depthString</A> is a string whose length
##     measures the depth in the recognition tree. It will be increased by one
##     character for each step we go into the tree, namely by <C>F</C> for
##     an image node, and <C>K</C> for a kernel. The top level begins with an
##     empty string. <A>knowledge</A> is an optional record the
##     components of which are copied into the new recognition node
##     which is created for the group <A>H</A>. Especially the component
##     <C>hints</C> can contain a list of additional find homomorphism
##     methods (described by records as in Section <Ref Sect="methoddatabases"/>).
#      The methods in <C>hints</C> and in <A>methoddb</A> are merged and sorted
#      into rank-descending order. The result is passed to
#      <Ref Func="CallMethods"/>.
##     This feature is intended to give hints
##     about prior knowledge about which find homomorphism method might succeed.
##     <P/>
##     The function performs the algorithm described above and returns either
##     <K>fail</K> in case of failure or a recognition node in case
##     of success. For the content and definition of recognition
##     nodes see Section <Ref Sect="rirecord"/>.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "RecogniseGeneric" );
DeclareSynonym("RecognizeGeneric", RecogniseGeneric);

DeclareGlobalFunction( "PrintTreePos" );
DeclareGlobalFunction( "TryFindHomMethod" );

# Helper functions for the generic part:

## <#GAPDoc Label="CalcNiceGens">
## <ManSection>
## <Func Name="CalcNiceGens" Arg="ri, origgens"/>
## <Returns>a list of preimages of the nice generators</Returns>
## <Description>
##     This is a wrapper function which extracts the value of the attribute
##     <Ref Attr="calcnicegens"/> and calls that function with the arguments
##     <A>ri</A> and <A>origgens</A>.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "CalcNiceGens" );
DeclareGlobalFunction( "ValidateHomomInput" );

## <#GAPDoc Label="CalcNiceGensGeneric">
## <ManSection>
## <Func Name="CalcNiceGensGeneric" Arg="ri, origgens"/>
## <Returns>a list of preimages of the nice generators</Returns>
## <Description>
##     This is the default function for leaf nodes for the attribute <Ref
##     Attr="calcnicegens"/> described above. It does the following: If the
##     value of the attribute <Ref Attr="slptonice"/> is set, then it must
##     be a straight line program expressing the nice generators in terms
##     of the original generators of this node. In that case, this straight
##     line program is executed with <A>origgens</A> as inputs and the
##     result is returned. Otherwise, <A>origgens</A> is returned as is.
##     Therefore a leaf node just has to do nothing if the nice generators
##     are equal to the original generators, or can simply store the right
##     straight line program into the attribute <Ref Attr="slptonice"/> to
##     fulfill its duties.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "CalcNiceGensGeneric" );

## <#GAPDoc Label="CalcNiceGensHomNode">
## <ManSection>
## <Func Name="CalcNiceGensHomNode" Arg="ri, origgens"/>
## <Returns>a list of preimages of the nice generators</Returns>
## <Description>
##     This is the default function for homomorphism node for the attribute
##     <Ref Attr="calcnicegens"/>. It just delegates to image and kernel of
##     the homomorphism, as the nice generators of a homomorphism (or isomorphism)
##     node are just the concatenation of the preimages of the nice generators
##     of the image with the nice generators of the kernel.
##     A find homomorphism method finding a homomorphism
##     or isomorphism does not have to do anything with respect to nice
##     generators.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "CalcNiceGensHomNode" );
DeclareGlobalFunction( "SLPforElementGeneric" );

## TODO: Documentation!
DeclareGlobalFunction( "CalcStdPresentationGenericLeaf" );
DeclareGlobalFunction( "CalcStdPresentationGenericNonLeaf" );
DeclareGlobalFunction( "CalcStdPresentationFromRelationsSLP" );
DeclareGlobalFunction( "CalcRelationsSLPGenericLeaf" );
DeclareGlobalFunction( "CalcRelationsSLPGenericNonLeaf" );

## <#GAPDoc Label="SLPforElement">
## <ManSection>
## <Func Name="SLPforElement" Arg="ri, x"/>
## <Returns>a straight line program expressing <A>x</A> in the nice generators.
## </Returns>
## <Description>
##     This is a wrapper function which extracts the value of the attribute
##     <Ref Attr="slpforelement"/> and calls that function with the arguments
##     <A>ri</A> and <A>x</A>.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "SLPforElement" );
DeclareOperation( "RandomElm", [ IsRecogNode, IsString, IsBool ] );
DeclareOperation( "RandomElmOrd", [ IsRecogNode, IsString, IsBool ] );
#DeclareOperation( "RandomElmPpd", [ IsRecogNode, IsString, IsBool ] );
DeclareOperation( "RandomOrdersSeen", [ IsRecogNode ] );
DeclareOperation( "StopStoringRandEls", [ IsRecogNode ] );
DeclareOperation( "GetElmOrd", [ IsRecogNode, IsRecord ] );
#DeclareOperation( "GetElmPpd", [ IsRecogNode, IsRecord ] );

# Some more user functions:

## <#GAPDoc Label="CompositionFactorsOfRecogNode">
## <ManSection>
## <Func Name="CompositionFactorsOfRecogNode" Arg="ri"/>
## <Returns>a list of records</Returns>
## <Description>
##     The composition factors of the group recognised by the recognition
##     node <A>ri</A>, as records of the form described for
##     <Ref Attr="LeafData"/>. They are in the order of a composition series
##     that passes through the kernel of every node of the tree, ascending:
##     the factors of the kernel of a node come before those of its image.
##     <P/>
##     The factors are read off <Ref Attr="LeafData"/> of the leaves.
##     For a leaf of type <C>"unknown"</C> they are computed, on the first
##     call, with <Ref Attr="CompositionSeries" BookName="ref"/>, in a
##     permutation representation taken from its stabiliser chain if it has
##     one, else in the group of the leaf, which a projective leaf does not
##     allow. If this shows the leaf to be soluble or simple, its type is
##     changed accordingly.
## <Log><![CDATA[
## gap> ri := RecogniseGroup(GL(4,3));;
## gap> List(CompositionFactorsOfRecogNode(ri), f -> f.name);
## [ "C2", "L4(3)", "C2" ]
## gap> CompositionFactorsOfRecogNode(ri)[2];
## rec( name := "L4(3)", order := 6065280, parameter := [ 4, 3 ],
##   series := "L" )
## ]]></Log>
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "CompositionFactorsOfRecogNode" );

## <#GAPDoc Label="DisplayCompositionFactors">
## <ManSection>
## <Func Name="DisplayCompositionFactors" Arg="ri"/>
## <Returns>nothing</Returns>
## <Description>
##     This function displays the composition factors returned by
##     <Ref Func="CompositionFactorsOfRecogNode"/>, starting at the top,
##     together with the orders of the terms of the composition series.
## <Log><![CDATA[
## gap> DisplayCompositionFactors(RecogniseGroup(GL(4,3)));
## Group of size 24261120
##  | C2
## Group of size 12130560
##  | L4(3)
## Group of size 2
##  | C2
## 1
## ]]></Log>
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "DisplayCompositionFactors" );

## <#GAPDoc Label="SLPforNiceGens">
## <ManSection>
## <Func Name="SLPforNiceGens" Arg="ri"/>
## <Returns>an SLP expressing the nice generators in the original ones</Returns>
## <Description>
##     This function assembles a possibly quite large straight line program
##     expressing the nice generators in terms of the original ones by using
##     the locally stored information in the recognition tree recursively.<P/>
##     You can concatenate straight line programs in the nice generators with
##     the result of this function to explicitly write an element in terms
##     of the original generators.
## </Description>
## </ManSection>
## <#/GAPDoc>
DeclareGlobalFunction( "SLPforNiceGens" );

DeclareGlobalFunction( "GetCompositionTreeNode" );
