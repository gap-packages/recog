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
##  FinalDescent for special linear groups, from SL(4,q) or SL(3,q) to
##  SL(2,q): [EHNPR] (see ../GoingDown.gi), Section 'Terminal groups and
##  initial groups'.
##
##  That paper leaves the concrete final descent path open. What is
##  implemented here is the following: a power of a random element is
##  scalar on a 1-space and on a hyperplane, and commutators of it and a
##  random conjugate generate an SL(2,q) on a 2-space, after Kantor and
##  Seress (see RECOG.SLn_godownfromd); RECOG.RecogniseSL2Natural finds
##  its standard generators. For d = 4 this needs q not in [2,3,4,5,9]:
##  for (q-1) | 8 the power is scalar or, for q = 9, a scalar times a
##  reflection, and for q = 4 it is 1 on the 1-space. For d = 3 it needs
##  q not in [2,3,4,7]: the power is scalar for q = 2, 4 and 1 on the
##  1-space for q = 3, and the commutators commute for q = 7; for q = 5
##  the test for an SL(2,q) also accepts SL(2,3). For these q,
##  constructive membership in SL(d,q) by a stabiliser chain yields the
##  SL(2,q).
##
#############################################################################

# The matrix of <el> on the span of the basis <bas> over <field>, or the
# group of these matrices if <el> is a group
RECOG.LinearAction := function(bas,field,el)
  local mat,vecs;
  if IsGroup(el) then
      return Group(List(GeneratorsOfGroup(el),
                        x->RECOG.LinearAction(bas,field,x)));
  fi;
  if IsBasis(bas) then
      vecs := BasisVectors(bas);
  else
      vecs := bas;
      bas := Basis(VectorSpace(field,bas),bas);
  fi;
  mat := List(vecs,v->Coefficients(bas,v*el));
  ConvertToMatrixRep(mat,field);
  return mat;
end;

#g=SL(d,q), given as a subgroup of SL(dim,q)
#output: [SL(2,q), and a basis for the 2-dimensional subspace where it acts
# Kantor and Seress (KS), "Black box classical groups", Mem. Amer. Math.
# Soc. 149 (2001), no. 708, Section 3.6.3, generalised from d = 3: a
# power yy of a random element is scalar on a 1-space <vec> and on a
# (d-1)-space, and for a random conjugate x = yy^z, commutators of x and
# yy generate an SL(2,q) on <vec, vec*z>. Deviations:
#  - KS choose the element by its ppd order and use its power to the
#    exponent 2(q+1); here, in the natural representation, its
#    characteristic polynomial has an irreducible factor of degree d-1,
#    and yy is its power of order q-1.
#  - KS take an SL(2,q) in <x,yy>, such as its derived group, and verify
#    it by recognising it (3.6.1); here a = [x,yy], b = a^yy, c = a^x
#    are taken if 20 random elements of <a,b,c> on <vec, vec*z> include
#    ones of orders q-1 and q+1. This proves SL(2,q) only for q >= 8:
#    2.S4 in SL(2,7) has elements of orders 6 and 8.
#  - The number of random selections is not bounded.
# For d = dim = 4 it needs q not in [2,3,4,5,9]: yy is scalar for
# (q-1) | 4 and a scalar times a reflection for q = 9, so the loops do
# not end, and yy is 1 on <vec> for q = 4, so es[2] is unbound.
# For d = dim = 3 it needs q not in [2,3,4,7], as does Lübeck, Magaard,
# O'Brien, "Constructive recognition of SL_3(q)", J. Algebra 316 (2007),
# Lemma 2.5, by which <x,yy> then contains that SL(2,q) for most z: x
# and yy act on <vec, vec*z> modulo scalars with order (q-1)/gcd(3,q-1),
# so yy is scalar for q = 2, 4, the commutators commute for q = 7, and yy
# is 1 on <vec> for q = 3. For q = 5 the order test also accepts SL(2,3).
RECOG.SLn_godownfromd:=function(g,q,d,dim)
  local y,yy,ready,order,es,dims,subsp,z,x,a,b,c,h,vec,vec2,
  pol,factors,degrees,comm1,comm2,comm3,image,basis,action,vs,readyqpl1,
  readyqm1,count,u,orderu,expecteddims;

  repeat
    ready:=false;
    y:=PseudoRandom(g);
    pol:=CharacteristicPolynomial(y);
    factors:=Factors(PolynomialRing(GF(q)),pol);
    degrees:=List(factors,Degree);
    if d-1 in degrees then
       order:=Order(y);
       if order mod (q-1)=0 then
          yy:=y^(order/(q-1));
       else
          yy:=One(y);
       fi;
       if not IsOne(yy) then
            es:= Eigenspaces(GF(q),yy);
            dims:=List(es,Dimension);
            # Since yy^(q-1)=1, yy is semisimple over GF(q).  We want
            # one 1-space, one (d-1)-space, and the fixed outside space
            # of dimension dim-d; the last one is absent when dim=d.
            expecteddims:=Filtered([1,d-1,dim-d], x -> x > 0);
            if AsSortedList(dims)=AsSortedList(expecteddims) then
               # yy is conjugate to diag(lambda*I_{d-1}, mu, I_{dim-d}) with
               # |lambda| = q-1 and mu = lambda^(1-d), as det(yy) = 1.
               # On the d-space, yy is lambda times a homology with
               # eigenvalue lambda^(-d). We need lambda^(-d) <> 1 (else yy is
               # scalar there), lambda^(-d) <> -1 (else <x,yy> is dihedral)
               # and mu <> 1. For d = 4 this excludes q in [2,3,4,5,9].
               es:=Filtered(es,x->Dimension(x)=1);
               vec:=Basis(es[1])[1];
               # If dim = d+1, the fixed space of g is a second
               # 1-dimensional eigenspace.
               if vec*yy=vec then
                  vec:=Basis(es[2])[1];
               fi;
               repeat
                  z:=PseudoRandom(g);
                  x:=yy^z;
                  a:=Comm(x,yy);
                  b:=a^yy;
                  c:=a^x;
                  comm1:= Comm(a,c);
                  comm2:=Comm(a,b);
                  comm3:=Comm(b,c);
                  # Let W be the d-space of g and H the lambda-eigenspace of yy
                  # in W. On W, yy is lambda times a homology with centre <vec>
                  # and axis H, x likewise with centre <vec*z> and axis H*z.
                  # So both preserve U = <vec, vec*z> and act as lambda on
                  # H meet H*z. Commutators cancel lambda: a, b, c act on U and
                  # trivially on a complement. They generate a subgroup of
                  # <yy, x>', usually all of it; see [KS01, 3.6.3].
                  if comm1<>One(a) and comm2<>One(a) and
                    comm3<>One(a) and Comm(comm1,comm2)<>One(a) then
                    # Cheap filter: <a,b,c> is non-abelian and not metabelian.
                    vec2:=vec*z;
                    vs:=VectorSpace(GF(q),[vec,vec2]);
                    basis:=Basis(vs);
                    # Non-constructive check that <a,b,c> induces SL(2,q) on
                    # U: find elements of orders q-1 and q+1 in the action.
                    # By Dickson [Hup67, II.8.27] this suffices for q >= 8;
                    # for q = 7, 2.S4 also passes.
                    # LinearAction returns matrices without memory, which is
                    # fine: image only serves this test and is discarded.
                    action:=List([a,b,c],x->RECOG.LinearAction(basis,q,x));
                    image:=Group(action);
                    count:=0;
                    readyqpl1:=false;
                    readyqm1:=false;
                    repeat
                       u:=PseudoRandom(image);
                       orderu:=Order(u);
                       if orderu = q-1 then
                          readyqm1:=true;
                       elif orderu = q+1 then
                          readyqpl1:=true;
                       fi;
                       if readyqm1 = true and readyqpl1 = true then
                          ready:=true;
                          break;
                       fi;
                       count:=count+1;
                     until count=20;
                  fi;
               until ready=true;
            fi;
       fi;
    fi;
  until ready;

  h:=Group(a,b,c);
  subsp:=VectorSpace(GF(q),[vec,vec2]);
  return [h,subsp];

end;

# FinalDescent for SL: <gens> are d x d matrices generating SL(d,q),
# d = 3 or 4, q = Size(<f>). An SL(2,q) found by RECOG.SLn_godownfromd is
# recognised by RECOG.RecogniseSL2Natural.
# Returns a record with the following components:
#  - `slp`: SLP in <gens> for the standard generators of an SL(2,q)
#  - `bas`: a d x d matrix whose first two rows span the space on which
#    this SL(2,q) acts and whose other rows span its fixed space; relative
#    to bas the standard generators are those of
#    RECOG.ClassicalStandardGenerators("SL", 2, f) on the first two rows
RECOG.SL_FinalDescent := function(gens, f)
  local d, q, std, h, sl2, sl2gens, V, fix, b, action, resl2, slp;

  d := NrRows(gens[1]);
  if not d in [3, 4] then
    ErrorNoReturn("RECOG.SL_FinalDescent: <gens> must be 3x3 or 4x4 ",
                  "matrices");
  fi;

  q := Size(f);

  # SLn_godownfromd does not apply to these fields, or does not prove its
  # result (see there); constructive membership in SL(d,q), by a
  # stabiliser chain, yields the SL(2,q) instead. Its targets are the
  # standard generators on the first two unit vectors, so bas is the
  # identity.
  if q in [2,3,4,5] or (d = 3 and q = 7) or (d = 4 and q = 9) then
    Info(InfoRecog_ClassicalNatural,1,"SL_n: base case SL(",d,",",q,")");
    std := List(RECOG.ClassicalStandardGenerators("SL", 2, f).all,
                M -> RECOG.EmbedBlock(d, f, [1, 2], M));
    return rec( slp := RECOG.FindStdGensUsingBSGS(Group(gens),std,false,false),
                bas := IdentityMat(d,f) );
  fi;

  Info(InfoRecog_ClassicalNatural,1,"SL_n: base case SL(2,",q,")");
  h := GroupWithMemory(gens);
  sl2 := RECOG.SLn_godownfromd(h,q,d,d);
  sl2gens := GeneratorsOfGroup(sl2[1]);
  V := BasisVectors(Basis(sl2[2]));
  fix := BasisVectors(Basis(Intersection(List(StripMemory(sl2gens),
             x -> VectorSpace(f, RECOG.FixspaceMat(x))))));
  Assert(1, Length(fix) = d - 2 and RankMat(Concatenation(V, fix)) = d);

  b := Basis(sl2[2],V);
  action := List(StripMemory(sl2gens),x->RECOG.LinearAction(b,f,x));
  resl2 := RECOG.RecogniseSL2Natural(Group(action),f);
  slp := CompositionOfStraightLinePrograms(resl2.slpstd, SLPOfElms(sl2gens));
  b := Concatenation(resl2.bas * V, fix);
  ConvertToMatrixRep(b,f);
  return rec( slp := slp, bas := b );
end;
