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
    factors:=Factors(pol);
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
