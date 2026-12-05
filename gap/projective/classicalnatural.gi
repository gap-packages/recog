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
##  Constructive recognition of classical groups in their natural
##  representation.
##
#############################################################################

# For the constructive recognition of classical groups in their natural
# representation: level 1 reports the phases, 2 each step, 3 each rejected
# random element.
DeclareInfoClass( "InfoRecog_ClassicalNatural" );

InstallMethod( CharacteristicPolynomial, "for a memory element matrix",
  [ IsMatrix and IsObjWithMemory ],
  function(m)
    return CharacteristicPolynomial(m!.el);
  end );

InstallMethod( Eigenspaces, "for a field and a memory element matrix",
  [ IsField, IsMatrix and IsObjWithMemory ],
  function( f, m )
    return Eigenspaces(f,m!.el);
  end );

RECOG.FindStdGensUsingBSGS := function(g,stdgens,projective,large)
  # stdgens generators for the matrix group g
  # returns an SLP expressing stdgens in the generators of g
  # set projective to true for projective mode
  # set large to true if we should not bother finding nice base points!
  local S,dim,gens,gm,i,l,strong;
  dim := DimensionOfMatrixGroup(g);
  if IsObjWithMemory(GeneratorsOfGroup(g)[1]) then
      gm := GroupWithMemory(StripMemory(GeneratorsOfGroup(g)));
  else
      gm := GroupWithMemory(g);
  fi;
  if HasSize(g) then SetSize(gm,Size(g)); fi;
  if large then
      S := StabilizerChain(gm,rec( Projective := projective,
        Cand := rec( points := One(g),
                     ops := ListWithIdenticalEntries(dim, OnLines) ) ) );
  else
      S := StabilizerChain(gm,rec( Projective := projective ) );
  fi;
  strong := ShallowCopy(StrongGenerators(S));
  ForgetMemory(S);
  l := List(stdgens,x->SiftGroupElementSLP(S,x));
  gens := EmptyPlist(Length(stdgens));
  for i in [1..Length(stdgens)] do
      if not l[i].isone then
          return fail;
      fi;
      Add(gens,ResultOfStraightLineProgram(l[i].slp,strong));
  od;
  return SLPOfElms(gens);
end;

# Now the code for writing SLPs:

# Returns a scalar multiple of the matrix y with entries in the field f, or
# fail if there is none. A projective element can reach a node with a scalar
# from a larger field than that of the node.
RECOG.ScaleMatrixIntoField := function(y,f)
  local pos;
  pos := PositionNonZeroInRow(y,1);
  if not y[1,pos] in f then
      y := y[1,pos]^-1 * y;
  fi;
  if not IsSubset(f,FieldOfMatrixList([y])) then
      return fail;
  fi;
  return y;
end;

# s: a non-zero scalar
# list: a list of certain primitive roots of unity, as
#       computed by SetupNormalisationListForPSLd
#
# This function considers s and all its multiples by the elements in
# list, and picks the smallest of them. It returns the multiplicator
# used to obtain that element from s.
RECOG.NormaliseScalarForPSLd := function(s,list)
  local min,minmul,t,u;
  min := s;
  minmul := s^0;
  for t in list do
      u := s*t;
      if u < min then
          min := u;
          minmul := t;
      fi;
  od;
  return minmul;
end;

# f: a finite field
# d: a positive integer
#
# Returns a list of primitive d-th roots of unity.
RECOG.SetupNormalisationListForPSLd := function(f,d)
  local e,i,list,z;
  list := EmptyPlist(d);
  z := PrimitiveRoot(f)^((Size(f)-1)/d);
  e := z;
  for i in [1..d-1] do
      Add(list,e);
      e := e * z;
  od;
  return list;
end;


# Express an element of PSL_d as an slp in terms of the standard generators
# of RECOG.ClassicalStandardGenerators.
SLPforElementFuncsProjective.PSLd := function(ri,x)
  local det,pos,root,s,slp,y;
  ri!.rewrite.count := ri!.rewrite.count + 1;
  if ri!.rewrite.count > 1000 then
      ri!.rewrite := RECOG.SL_RewriteSetup(ri!.dimension,ri!.field);
  fi;
  y := ri!.nicebas * x * ri!.nicebasi;
  y := RECOG.ScaleMatrixIntoField(y,ri!.field);
  if y = fail then
      return fail;
  fi;
  det := DeterminantMat(y);
  if not IsOne(det) then
      # At this point, y is in the kernel of the determinant map *mod scalars*.
      # That means that det may not be 1 -- it can be any d-th power.
      # We thus can compute a d-th root of 1/det, and scale y with it,
      # in order to obtain a matrix with determinant 1 in the same
      # projective class.
      root := RootFFE(ri!.field,1/det,Length(y));
      if root = fail then
          return fail;
      fi;
      y := y * root;
  fi;
  # At this point, y has determinant 1; but we consider it modulo scalars.
  # To make sure that different coset reps behave the same, we scale it
  # with a suitable primitive d-th root of unity.
  if not IsBound(ri!.normlist) then
      ri!.normlist := RECOG.SetupNormalisationListForPSLd(ri!.field,
                                                          ri!.gcd.gcd);
  fi;
  pos := PositionNonZeroInRow(y, 1);
  s := RECOG.NormaliseScalarForPSLd(y[1,pos],ri!.normlist);
  slp := RECOG.SL_Rewrite(ri!.rewrite,s * y);
  return slp;
end;

# The group with memory for RECOG.FindStdGens_* in ClassicalNatural: on
# <gens> if they are the generators of <ri> scaled (<changed>), else the
# generators of ri with memory, with the random elements of ri
RECOG.ClassicalNaturalGroupWithMemory := function(ri,gens,changed)
  local gm,pr;
  if changed then
      gm := GroupWithMemory(gens);
      pr := ProductReplacer(GeneratorsOfGroup(gm),rec(maxdepth := 500));
      gm!.pseudorandomfunc := [rec( func := Next, args := [pr] )];
  else
      # a stamp of its own, so that the first random elements are those
      # the naming test drew
      gm := Group(ri!.gensHmem);
      gm!.pseudorandomfunc := [rec(func := function(ri,name,bool)
                                      return RandomElm(ri,name,bool).el;
                                    end,
                            args := [ri,"ClassicalNaturalStdGens",true])];
  fi;
  return gm;
end;

#! @BeginChunk ClassicalNatural
#! This method recognises <M>PSL(d,q)</M> in its natural projective
#! representation constructively; despite its name, it recognises no other
#! classical group so far. Let <A>G</A> be the group generated by the
#! matrices that represent the projective group. The method returns
#! <K>TemporaryFailure</K> unless <Ref Func="RecogniseClassical"/> finds that
#! <A>G</A> contains <M>SL(d,q)</M>. It then scales each generator by a
#! <M>d</M>-th root of the inverse of its determinant, so that the generators
#! lie in <M>SL(d,q)</M>. These roots lie in <M>GF(q)</M>: in
#! <Ref Var="FindHomDbProjective"/>,
#! <Ref Subsect="ProjDeterminant" Style="Text"/> has rank 1300 and this method
#! rank 1050, so the method selection tries ProjDeterminant first (see
#! Chapter <Ref Chap="methsel"/>). If the determinant of some generator is
#! not a <M>d</M>-th power, ProjDeterminant succeeds, and this method only
#! sees its kernel, in which all determinants are <M>d</M>-th powers.
#! <P/>
#! For <M>d = 2</M> it computes standard generators of <M>SL(2,q)</M>
#! directly, for <M>q > 5</M> along the lines of
#! <Cite Key="CLG01" Where="Section 2"/>. For <M>d \ge 3</M> it follows the
#! GoingDown of <Cite Key="EHN+"/>: it restricts the group to the sum of the
#! bodies of two stingray elements, which act irreducibly on a subspace of
#! small dimension, their body, and as the identity on a complement, until it
#! reaches an <M>SL(4,q)</M>. In this, or in an <M>SL(3,q)</M>, it finds an
#! <M>SL(2,q)</M> acting on a <M>2</M>-dimensional subspace as in
#! <Cite Key="KS01" Where="3.6.3"/>, or for small <M>q</M> by a stabiliser
#! chain. The GoingUp of the same paper then finds the standard generators of
#! <M>SL(d,q)</M> in one step, from those of the <M>SL(2,q)</M> and one random
#! element. Elements are written as straight line programs in the standard
#! generators by elimination, with cached words for the root elements, and the
#! node becomes a leaf of size <M>|PSL(d,q)|</M>. Whenever the projective
#! space has at most 1000 points, the method hands the group to
#! <Ref Subsect="StabilizerChainProj" Style="Text"/> instead.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "ClassicalNatural",
"check whether it is a classical group in its natural representation",
function(ri)
  local g,changed,classical,d,det,f,gcd,gens,gm,i,q,root,std;
  g := Grp(ri);
  d := ri!.dimension;
  f := ri!.field;
  q := Size(f);
  RECOG.SetPseudoRandomStamp(g,"ClassicalNatural");

  # First check whether we are applicable:
  classical := RecogniseClassical(g);
  if classical.isSLContained <> true then
      Info(InfoRecog,2,"ClassicalNatural: Is not PSL.");
      return TemporaryFailure; # FIXME: TemporaryFailure here really correct?
  fi;

  # Now get rid of nasty determinants:
  gens := ShallowCopy(GeneratorsOfGroup(g));
  changed := false;
  gcd := Gcdex(d,q-1);
  for i in [1..Length(gens)] do
      det := DeterminantMat(gens[i]);
      if not IsOne(det) then
          root := RootFFE(f, det^-1, d);
          if root = fail then
              Info(InfoRecog,2,
                   "ClassicalNatural: determinant cannot be normalized in field.");
              return fail;
          fi;
          gens[i] := gens[i] * root;
          changed := true;
      fi;
  od;

  gm := RECOG.ClassicalNaturalGroupWithMemory(ri,gens,changed);

  if d = 2 then
      # We only have to check for (P)SL_2 since otherwise the subfield
      # method will detect it. Note that this is a projective method,
      # but a projective group contains PSL_2 if and only if the matrix
      # group generated by the same matrices (possibly scaled to make
      # the determinant to be 1) contains SL_2.
      Info(InfoRecog,2,"ClassicalNatural: this is PSL_2!");
      std := RECOG.RecogniseSL2Natural(gm,f);
      ri!.comment := "PSL2";
  else
      # Do not run the generic code in small cases:
      if (q^d-1)/(q-1) <= 1000 then
          Info(InfoRecog,2,"Classical natural: SL(",d,",",q,"): small ",
               "case, handing over to Schreier-Sims.");
          ri!.comment := Concatenation("SL(",String(d),",",String(q),")",
                                       "_StabilizerChain");
          # PSL(d,q) is simple here, so the chain makes ri a leaf
          SetLeafData(ri,RECOG.LeafDataPSL(d,q,"strong"));
          return FindHomMethodsProjective.StabilizerChainProj(ri);
      fi;
      Info(InfoRecog,2,"ClassicalNatural: this is PSL_n!");
      std := RECOG.FindStdGens_SL(gm);
      ri!.comment := "PSLd";
  fi;
  Setslptonice(ri,std.slpstd);
  ri!.nicebas := std.bas;
  ri!.nicebasi := std.basi;
  SetNiceGens(ri,List(RECOG.ClassicalStandardGenerators("SL",d,f).all,
              x->std.basi*x*std.bas));
  ri!.rewrite := RECOG.SL_RewriteSetup(d,f);
  ri!.gcd := gcd;
  SetFilterObj(ri,IsLeaf);
  SetSize(ri,Product([0..d-1],i->(q^d-q^i))/((q-1)*gcd.gcd));
  SetIsRecogInfoForSimpleGroup(ri,d > 2 or q > 3);
  SetLeafData(ri,RECOG.LeafDataPSL(d,q,"SL"));
  Setslpforelement(ri,SLPforElementFuncsProjective.PSLd);
  return Success;
end);
