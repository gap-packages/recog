#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  This file's authors include Max Neunhöffer, Ákos Seress.
##
##  Copyright of recog belongs to its developers whose names are too numerous
##  to list here. Please refer to the COPYRIGHT file for details.
##
##  SPDX-License-Identifier: GPL-3.0-or-later
##
##
##  FinalDescent for special linear groups, from SL(4,q) to SL(2,q)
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

# FinalDescent for SL, the base case of RECOG.FindStdGens_SL: <data> is
# the result [h, V] of RECOG.SLn_constructsl2 for SL(d,q), q = Size(<f>),
# where h, with memory, acts as SL(n,q) on V, n = 2, or n = 4 for q in
# [2,3,4,5,9].
# Returns a record with the following components:
#  - `slp`: SLP in the generators of h for the standard generators
#    RECOG.MakeSL_StdGens(p,ext,n,n) of its action on V, relative to the
#    first n rows of bas
#  - `bas`: a d x d matrix whose first n rows span V and whose other rows
#    span the fixed space of h
RECOG.SL_FinalDescent := function(data, f)
  local V,b,bas,ext,nu,nu2,p,q,resl2,sl2,sl2gens,sl2genss,slp,slpsl2std,st,
        stdgens,i,ex;

  p := Characteristic(f);
  q := Size(f);
  ext := DegreeOverPrimeField(f);

  bas := ShallowCopy(BasisVectors(Basis(data[2])));
  sl2 := data[1];
  sl2gens := StripMemory(GeneratorsOfGroup(sl2));
  V := data[2];
  b := Basis(V,bas);
  sl2genss := List(sl2gens,x->RECOG.LinearAction(b,f,x));

  if q in [2,3,4,5,9] then
      Info(InfoRecog_ClassicalNatural,1,"SL_n: base case SL(4,",q,")");
      stdgens := RECOG.MakeSL_StdGens(p,ext,4,4).all;
      slpsl2std := RECOG.FindStdGensUsingBSGS(Group(sl2genss),stdgens,
                                              false,false);
      nu := List(sl2gens, RECOG.FixspaceMat);
      ex := SumIntersectionMat(nu[1],nu[2])[2];
      for i in [3..Length(nu)] do
          ex := SumIntersectionMat(nu[3],ex);
      od;
      Append(bas,ex);
      ConvertToMatrixRep(bas,q);
  else
      # Now compute the natural SL2 action and run constructive recognition:
      Info(InfoRecog_ClassicalNatural,1,"SL_n: base case SL(2,",q,")");
      sl2genss := GeneratorsWithMemory(sl2genss);
      resl2 := RECOG.RecogniseSL2Natural(Group(sl2genss),f);
      slpsl2std := SLPOfElms(resl2.all);
      bas := resl2.bas * bas;
      # We need the actual transvections:
      slp := SLPOfElms([resl2.s[1],resl2.t[1]]);
      st := ResultOfStraightLineProgram(slp,
                                        StripMemory(GeneratorsOfGroup(sl2)));

      # Extend basis by something invariant under SL2:
      nu := RECOG.FixspaceMat(StripMemory(st[1]));
      nu2 := RECOG.FixspaceMat(StripMemory(st[2]));
      Append(bas,SumIntersectionMat(nu,nu2)[2]);
      ConvertToMatrixRep(bas,q);
  fi;

  return rec( slp := slpsl2std, bas := bas );
end;
