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
## The semilinear rewrite below follows the construction in [CNRD09],
## Section 6.4, for the irreducible-but-not-absolutely-irreducible case.
##
##  Handle the (projective) semilinear and subfield cases.
##
#############################################################################

##
##  Input: `inforec` from `RECOG.WriteOverBiggerFieldWithSmallerDegreeFinder`
##  and a matrix `gen` on the original F-space V.
##
##  Output: either the corresponding matrix on the E-space V_E, where
##  E = End_{F G}(V) is represented as GF(q^d), or `fail` if `gen` does not
##  preserve the E-vector space structure encoded by `inforec`.
##
##  This is the "write over a bigger field with smaller degree" step from
##  [CNRD09, Section 6.4]: after choosing an E-adapted basis of V, valid
##  inputs become block matrices whose d x d blocks are multiplication maps
##  by elements of E.
##
RECOG.WriteOverBiggerFieldWithSmallerDegree :=
  function( inforec, gen )
    # inforec needs:
    #  bas, basi, sample, newdim, FF, d, qd from the Finder
    local col, coords, i, k, newgen, row, t, val, d;

    if IsProjectiveMatrix(gen) then
        return RECOG.ProjectiveImage(RECOG.WriteOverBiggerFieldWithSmallerDegree,
                                     inforec, gen);
    fi;
    d := inforec.d;
    gen := inforec.bas * gen * inforec.basi;

    # since the input is projective, it may happen that it is not over the right
    # field -- in that case, we scale the matrix so that the first non-zero entry
    # is in the right field; then either all entries are, or else the input matrix
    # is not valid and we later return `fail`
    i := PositionNonZeroInRow(gen, 1);
    if not gen[1,i] in GF(inforec.q) then
      gen := gen / gen[1,i];
    fi;
    newgen := [];  # FIXME: this will later be:
    #newgen := Matrix([],Length(inforec.sample),inforec.bas);
    for i in [1..inforec.newdim] do
        row := ListWithIdenticalEntries(inforec.newdim,Zero(inforec.FF));
        ConvertToVectorRep(row,inforec.qd);
        # FIXME: this will later be:
        # row := ZeroVector(inforec.newdim,inforec.sample);
        for k in [1..inforec.newdim] do
            # The first row of each d x d block is the coordinate vector of
            # the field element describing the E-linear map on that block.
            val := Sum([1..d], t -> gen[(i-1)*d+1,(k-1)*d+t] * inforec.pows[t]);

            # Validation: every row must be multiplication by the same field element
            # on the basis 1, alpha, ..., alpha^(d-1) of E/F.
            for t in [1..d] do
                coords := Coefficients(inforec.powsbasis, inforec.pows[t] * val);
                if coords = fail then
                    return fail;
                fi;
                col := gen[(i-1)*d+t]{[(k-1)*d+1..k*d]};
                if col <> coords then
                    return fail;
                fi;
            od;

            row[k] := val;
        od;
        Add(newgen,row);
        # FIXME: this will go eventually:
        ConvertToMatrixRep(newgen,inforec.qd);
    od;
    return newgen;
  end;

##
##  Input: an irreducible but not absolutely irreducible MeatAxe module `m`
##  over F = GF(q).
##
##  Output: a record containing:
##    `newgens`  the generators rewritten as matrices of size dim/d over GF(q^d)
##    `inforec`  the basis change and field data needed to rewrite later inputs
##
##  The centralising matrix `e := MTX.FieldGenCentMat(m)` generates
##  E = End_{F G}(V). Following [CNRD09, Section 6.4], we use `e` to view V
##  as an E-vector space and construct an E-adapted basis by spinning in
##  blocks of length d over E instead of single vectors over F.
##
RECOG.WriteOverBiggerFieldWithSmallerDegreeFinder := function(m)
  # m a MeatAxe-module
  local F,bas,d,dim,e,fac,facs,gens,i,inforec,j,k,mp,mu,new,newgens,pr,q,v;

  if not MTX.IsIrreducible(m) then
      ErrorNoReturn("cannot work for reducible modules");
  elif MTX.IsAbsolutelyIrreducible(m) then
      ErrorNoReturn("cannot work for absolutely irreducible modules");
  fi;

  F := MTX.Field(m);
  q := Size(F);
  d := MTX.DegreeSplittingField(m)/DegreeOverPrimeField(F);
  e := MTX.FieldGenCentMat(m);  # in comments we call the centralising field E
  gens := MTX.Generators(m);
  dim := MTX.Dimension(m);
  # Choose the first standard basis vector as our first basis vector:
  v := ZeroVector(dim,gens[1][1]);
  v[1] := One(F);
  bas := [v]; # FIXME, this will later be:
  #bas := Matrix([v],Length(v),gens[1]);

  # The powers of e generate the first E-line through v, namely
  # v, v*e, ..., v*e^(d-1). These vectors form the first block of the
  # eventual E-adapted basis.
  for i in [1..d-1] do
      Add(bas,bas[i]*e);
  od;
  #mu := MutableBasis(F,bas);  # for membership test
  mu := rec( vectors := [], pivots := [] );
  for i in bas do
      RECOG.CleanRow(mu,ShallowCopy(i),true,fail);
  od;
  # Spin up as in a standard basis computation, but whenever a new F-vector
  # appears we immediately add its whole E-orbit. Thus the list grows in
  # blocks of length d, one block for each basis vector over E.
  i := 1;
  while Length(bas) < dim do
      for j in [1..Length(gens)] do
          new := bas[i] * gens[j];
          if not RECOG.CleanRow(mu, ShallowCopy(new), true, fail) then
          #if CloseMutableBasis(mu, new) then
              Add(bas,new);
              for k in [1..d-1] do
                  new := new * e;
                  RECOG.CleanRow(mu,ShallowCopy(new),true,fail);
                  Add(bas,new);
                  #CloseMutableBasis(mu,new);
              od;
          fi;
      od;
      # Move to the next E-basis vector, skipping over the d vectors that
      # form its E-orbit in the F-basis.
      i := i + d;
  od;

  # FIXME: this will later go:
  # was: ConvertToMatrixRep(bas,q^d);  but this seems to be a bug!!!
  ConvertToMatrixRep(bas,q);

  # Since the module is irreducible i will not run over the length of bas
  # now we can write down the new action over the bigger field immediately:
  newgens := [];
  inforec := rec( bas := bas, basi := bas^-1, FF := GF(F,d), d := d,
                  qd := q^d, q := q );
  mp := MTX.FGCentMatMinPoly(m);
  facs := Factors(PolynomialRing(inforec.FF),mp : stopdegs := [1]);
  fac := First(facs,x->Degree(x)=1);
  pr := -(CoefficientsOfLaurentPolynomial(fac)[1][1]);
  inforec.pows := [pr^0];
  for k in [1..d-1] do
      Add(inforec.pows,inforec.pows[k]*pr);
  od;
  # These are the basis vectors 1, alpha, ..., alpha^(d-1) of E/F, where
  # alpha = pr is a root of the minimal polynomial of the centralising field
  # generator. They let us pass between d x d blocks over F and scalars in E.
  inforec.powsbasis := Basis(inforec.FF, inforec.pows);
  inforec.newdim := dim/inforec.d;
  inforec.sample := ListWithIdenticalEntries(inforec.newdim,Zero(inforec.FF));

  # FIXME: this will later go:
  ConvertToVectorRep(inforec.sample,inforec.qd);

  for j in [1..Length(gens)] do
      new := RECOG.WriteOverBiggerFieldWithSmallerDegree(inforec,gens[j]);
      if new = fail then
          ErrorNoReturn("internal error: semilinear basis rejected a generator");
      fi;
      Add(newgens,new);
  od;
  return rec( newgens := newgens, inforec := inforec );
end;

#! @BeginChunk NotAbsolutelyIrred
#! If an irreducible projective group <A>G</A> acts absolutely irreducibly
#! then this method returns <K>NeverApplicable</K>. If <A>G</A> is not absolutely
#! irreducible then a homomorphism into a smaller dimensional representation
#! over an extension field is defined. A hint is handed down to the image that
#! no test for absolute irreducibility has to be done any more. Another hint
#! is handed down to the kernel indicating that the only possible kernel
#! elements can be elements in the centraliser of <A>G</A> in <M>PGL(d,q)</M>
#! that come from scalar matrices in the extension field.
#!
#! This is the irreducible-but-not-absolutely-irreducible branch of the
#! semilinear reduction from
#! <Cite Key="CNRD09" Where="Section 6.4, Proposition 6.4 and Theorem 6.5"/>.
#! In the present situation the semilinear action has trivial field
#! automorphism part, so the whole group can be rewritten over
#! <M>GF(q^e)</M> in dimension <M>d/e</M>.
#!
#! The method returns only <K>Success</K> or <K>NeverApplicable</K>.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "NotAbsolutelyIrred",
"write over a bigger field with smaller degree",
function(ri)
  local G,H,hom,m,poss,r;

  G := Grp(ri);
  RECOG.SetPseudoRandomStamp(G,"NotAbsolutelyIrred");

  # check whether the action is absolutely irreducibly; this information may
  # either be coming from above, or else will be determined using the Meataxe.
  if RECOG.IsAbsolutelyIrreducible(ri) then
      return NeverApplicable;
  fi;

  m := RECOG.MeataxeModule(ri);
  Info(InfoRecog,2, "Rewriting generators over larger field with smaller ",
                    "degree, factor=", MTX.DegreeSplittingField(m));

  r := RECOG.WriteOverBiggerFieldWithSmallerDegreeFinder(m);
  r.inforec.ranges := Immutable([ [ 1 .. r.inforec.newdim ] ]);
  H := GroupWithGenerators(List(r.newgens,
                                x -> ProjectiveMatrixNC(x, r.inforec.ranges)));
  hom := GroupHomByFuncWithData(G,H,RECOG.WriteOverBiggerFieldWithSmallerDegree,
                                r.inforec);
  SetIsInjective(hom,true);   # this only holds for matrix groups, not for
  SetIsSurjective(hom,true);  # projective groups!
                              # But as a GAP homomorphism between matrix
                              # groups, it is an isomorphism.

  # Now report back:
  SetHomom(ri,hom);
  Setvalidatehomominput(ri,
      function(ri,x)
        return RECOG.WriteOverBiggerFieldWithSmallerDegree(r.inforec, x) <> fail;
      end);

  # Hand down hint that no MeatAxe run is needed nor can help:
  RECOG.SetIsAbsolutelyIrreducible(InitialDataForImageRecogNode(ri), true);

  # Generators that become scalars over the bigger field lie in the kernel.
  # Random kernel elements can miss them: for cyclic G, product replacement
  # may return only elements of a proper subgroup for a long stretch.
  poss := Filtered([1..Length(r.newgens)], i -> RECOG.IsScalarMat(r.newgens[i]));
  Append(gensN(ri), ri!.gensHmem{poss});

  # There might be a kernel, because we have more scalars over the bigger
  # field, so go for it, however, fewer generators should suffice:
  # Also, doing normal closure will not help!
  findgensNmeth(ri).method := FindKernelRandom;
  findgensNmeth(ri).args := [5];
  Setimmediateverification(ri, true);
  AddMethod(InitialDataForKernelRecogNode(ri).hints,
            FindHomMethodsProjective.BiggerScalarsOnly,
            2000);
  InitialDataForKernelRecogNode(ri).degsplittingfield := MTX.DegreeSplittingField(m)
                                   / DegreeOverPrimeField(ri!.field);
  InitialDataForKernelRecogNode(ri).biggerscalarsrewrite := r.inforec;

  return Success;
end);

RECOG.BiggerScalarsExponent := function(data, x)
  local el, exp;
  if IsProjectiveMatrix(x) then
      x := Matrix(x);
  fi;
  el := RECOG.WriteOverBiggerFieldWithSmallerDegree(data.rewrite, x);
  if el = fail or not RECOG.IsScalarMat(el) then
      return fail;
  fi;
  exp := LogFFE(el[1,1], data.generator);
  if exp = fail then
      return fail;
  fi;
  return exp mod data.modulus;
end;

SLPforElementFuncsProjective.BiggerScalarsOnly := function(ri, x)
  local exp;
  exp := RECOG.BiggerScalarsExponent(ri!.biggerscalarsdata, x);
  if exp = fail or exp mod ri!.biggerscalarsgcd <> 0 then
      return fail;
  fi;
  return StraightLineProgramNC(
      [[1, (exp / ri!.biggerscalarsgcd) mod ri!.biggerscalarsorder]], 1);
end;

#! @BeginChunk BiggerScalarsOnly
#! This kernel method is used only after
#! <Ref Subsect="NotAbsolutelyIrred" Style="Text"/>. In the projective version
#! of <Cite Key="CNRD09" Where="Theorem 6.5"/>, rewriting over
#! <M>GF(q^e)</M> leaves a second kernel consisting only of
#! <M>GF(q^e)</M>-scalars modulo <M>GF(q)</M>-scalars.
#! Using the rewrite data prepared by
#! <Ref Subsect="NotAbsolutelyIrred" Style="Text"/>, the method
#! rewrites kernel elements over <M>GF(q^e)</M>, verifies that they are scalar
#! matrices there, and identifies their exponents modulo the
#! <M>GF(q)</M>-scalars. The resulting quotient is cyclic of order dividing
#! <M>(q^e-1)/(q-1)</M>, so the method recognizes it directly as a cyclic
#! projective leaf.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "BiggerScalarsOnly",
"handle extension-field scalars left by the C3 rewrite",
function(ri)
  # We come here only hinted. The projective quotient of the remaining
  # extension-field scalars is cyclic, so we recognize it directly by
  # discrete logs modulo the base-field scalars.
  local G, data, exps, gcd, i, l, pows, rep, subset;
  G := Grp(ri);
  data := rec(
      rewrite := ri!.biggerscalarsrewrite,
      modulus := (ri!.biggerscalarsrewrite.qd - 1)
                 / (ri!.biggerscalarsrewrite.q - 1),
      generator := Z(ri!.biggerscalarsrewrite.qd)
  );
  exps := List(GeneratorsOfGroup(G), x -> RECOG.BiggerScalarsExponent(data, x));
  if fail in exps then
      return NeverApplicable;
  fi;
  subset := Filtered([1..Length(exps)], i -> exps[i] <> 0);
  if subset = [] then
      return FindHomMethodsGeneric.TrivialGroup(ri);
  fi;

  pows := exps{subset};
  Add(pows, data.modulus);
  gcd := Gcd(Integers, pows);
  rep := GcdRepresentation(Integers, pows);
  l := [];
  for i in [1..Length(pows)-1] do
      if rep[i] <> 0 then
          Add(l, subset[i]);
          Add(l, rep[i]);
      fi;
  od;

  Setslptonice(ri, StraightLineProgramNC([[l]], Length(GeneratorsOfGroup(G))));
  Setslpforelement(ri, SLPforElementFuncsProjective.BiggerScalarsOnly);
  ri!.biggerscalarsdata := data;
  ri!.biggerscalarsgcd := gcd;
  ri!.biggerscalarsorder := data.modulus / gcd;
  SetSize(ri, ri!.biggerscalarsorder);
  SetFilterObj(ri, IsLeaf);
  SetLeafData(ri, RECOG.LeafDataPcgs([1], [ri!.biggerscalarsorder]));

  return Success;
end);

# The following are for subfield computations:

RECOG.ScalarToMultiplyIntoSmallerField := function(m,k)
  # This assumes that m is an invertible matrix over a finite field k.
  # Returns either fail or a record r with components
  #  r.scalar
  #  r.field
  #  r.mat
  # such that r.mat = r.scalar * m and r.mat has entries in r.field
  # and r.field is a field contained in Field(m).
  local f,mm,pos,s;
  if IsPrimeField(k) then
      return fail;
  fi;
  pos := PositionNonZeroInRow(m, 1);
  s := m[1,pos]^-1;
  mm := s * m;
  f := FieldOfMatrixList([mm]);
  if k = f then
      return fail;
  fi;
  return rec( mat := mm, scalar := s, field := f );
end;

RECOG.ScalarsToMultiplyIntoSmallerField := function(l,k)
  # The same as above but for a list of matrices. Returns either fail
  # or a record:
  #  r.scalars
  #  r.newgens
  #  r.field
  local f,i,newgens,r,scalars;
  scalars := [];
  newgens := [];
  f := PrimeField(k);
  for i in [1..Length(l)] do
      r := RECOG.ScalarToMultiplyIntoSmallerField(l[i],k);
      if r = fail then
          return fail;
      elif not IsSubset(f, r.field) then
          f := ClosureField(f,r.field);
          if f = k then
              return fail;
          fi;
      fi;
      scalars[i] := r.scalar;
      newgens[i] := r.mat;
  od;
  return rec(scalars := scalars, newgens := newgens, field := f);
end;

RECOG.BaseChangeForSmallestPossibleField := function(grp,mtx)
  # grp is a matrix group over k, which must be a finite field. mtx must be
  # the GModuleByMats(GeneratorsOfGroup(grp),k).
  # The module mtx must be irreducible (not necessarily absolutely irred).
  # A subfield f of k has property (*), if and only if there
  # is an invertible matrix t with entries in k such that for every generator
  # x in gens t*x*t^-1 has entries in f.
  # Lemma: There is a smallest subfield f of k with property (*).
  # This function either returns fail (in case f=k) or returns a record r
  # with the following components:
  #   r.t       : the matrix t
  #   r.ti      : the inverse of t
  #   r.newgens : the list of generators t * x * ti
  #   r.field   : the smaller field

  local a,algel,b,bi,charPoly,deg,dim,element,f,facs,field,g,i,newgens,
        r,scalars,seb,v,w,k;

  k := MTX.Field(mtx);
  f := PrimeField(k);
  MTX.IsAbsolutelyIrreducible(mtx);  # To ensure that the following works:
  deg := MTX.DegreeSplittingField(mtx)/DegreeOverPrimeField(k);

  # Now try to find an IdWord:
  element := false ;
  a := Zero(GeneratorsOfGroup(grp)[1]);
  dim := Length(a);
  while element = false do
    a := a + Random(f) * PseudoRandom(grp);

    # Check char. polynomial of a to make sure it lies in smallField [ x ]
    charPoly := CharacteristicPolynomial(a);
    field := Field(CoefficientsOfLaurentPolynomial(charPoly)[1]);
    if not IsSubset(f, field) then
        f := ClosureField(f,field);
        if Size(f) >= Size(k) then
            return fail;
        fi;
    fi;

    # FIXME: We only take factors that occur just once (good factors)!
    # Over f, not the coefficient field: finer factors find IdWords sooner.
    facs := Collected(Factors(PolynomialRing(f), charPoly
                              : onlydegs := [1..3]));
    facs := Filtered(facs,x->x[2] = 1);

    i := 1;
    while i <= Length(facs) do
        algel := Value(facs[i][1],a);
        v := MutableCopyMat(NullspaceMat(algel));
        if Length(v) = deg then  # this is an IdWord!
            break;
        fi;
        i := i + 1;
    od;

    if i <= Length(facs) then   # we were successful!
        element := algel;
    fi;
  od;

  # If we have reached this position, we have an idword and now spin up:
  seb := rec( vectors := [], pivots := [] );
  b := [ShallowCopy(v[1])];
  RECOG.CleanRow(seb,v[1],true,fail);
  i := 1;
  while Length(b) < dim do
      for g in GeneratorsOfGroup(grp) do
          w := b[i] * g;
          if not RECOG.CleanRow(seb, ShallowCopy(w), true, fail) then
              Add(b,w);
          fi;
      od;
      i := i + 1;
  od;
  ConvertToMatrixRep(b);
  bi := b^-1;
  newgens := List(GeneratorsOfGroup(grp),x->b*x*bi);
  f := FieldOfMatrixList(newgens);
  if f = k then
      return fail;
  fi;
  return rec( newgens := newgens, field := f, t := b, ti := bi );
end;

RECOG.ForceToOtherField := function(m,field)
  local fieldsize,n,v,w,q;
  n := [];
  fieldsize := Size(field);
  for v in m do
      w := List(v,x->x);  # this unpacks
      # Note: we used to call ConvertToVectorRep(w,fieldsize), which
      # also would save us work down the line; however, unfortunately
      # this may run into an error instead of returning fail, so we have
      # to resort to the following, which is somewhat less efficient if
      # some rows are already defined over subfields.
      q := ConvertToVectorRep(w);
      if IsBool(q) then
        if fieldsize <= 256 or not ForAll(w, x -> x in field) then
          return fail;
        elif fieldsize <= MAXSIZE_GF_INTERNAL then
          # Convert to the internal representation of FFEs.
          w:= List( w, AsInternalFFE );
        fi;
      elif (fieldsize mod q) <> 0 then
          return fail;
      fi;
      Add(n,w);
  od;
  ConvertToMatrixRep(n,field);
  return n;
end;

RECOG.HomDoBaseAndFieldChange := function(data,el)
  local m,p;
  if IsProjectiveMatrix(el) then
      return RECOG.ProjectiveImage(RECOG.HomDoBaseAndFieldChange, data, el);
  fi;
  m := data.t * el * data.ti;
  p := PositionNonZeroInRow(m, 1);
  if not m[1,p] in data.field then
      m := (m[1,p]^-1) * m;     # this gets rid of any possible scalar
                                 # from some bigger field
  fi;
  return RECOG.ForceToOtherField(m,data.field);
end;

#! @BeginChunk Subfield
#! This method handles the direct subfield reduction for irreducible
#! projective groups. If <A>G</A><M>\le PGL(d,q)</M> can be conjugated into
#! <M>PGL(d,q_0)</M> for a proper subfield <M>GF(q_0)</M> of <M>GF(q)</M>
#! without needing extra projective scalar adjustments, then the method
#! returns <K>Success</K> and installs the corresponding isomorphism.
#! Otherwise it returns <K>NeverApplicable</K>.
#!
#! This is the easy part of the <M>C_5</M> reduction from
#! <Cite Key="CNRD09" Where="Section 6.3, Theorem 6.3"/>, using the
#! smallest-field base change described earlier there.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "Subfield",
"write over a smaller field with same degree",
function(ri)
    # We assume G to be absolutely irreducible, although this is not
    # necessary:
    local m,G,H,b,dim,f,hom;
    G := Grp(ri);
    RECOG.SetPseudoRandomStamp(G,"Subfield");

    f := ri!.field;
    if IsPrimeField(f) then
        return NeverApplicable;     # nothing to do
    fi;

    m := RECOG.MeataxeModule(ri);
    if not MTX.IsIrreducible(m) then
        return NeverApplicable;     # not our case
    fi;
    b := RECOG.BaseChangeForSmallestPossibleField(RECOG.MatrixGrp(ri),m);
    if b <> fail then
        dim := ri!.dimension;
        b.ranges := Immutable([ [ 1 .. dim ] ]);
        Info(InfoRecog, 2, StringFormatted(
             "Conjugating group from GL({},{}) into GL({},{}).",
             dim, f, dim, b.field));
        # Do base change isomorphism:
        H := GroupWithGenerators(List(b.newgens,
                                      x -> ProjectiveMatrixNC(x, b.ranges)));
        hom := GroupHomByFuncWithData(G,H,RECOG.HomDoBaseAndFieldChange,b);
        SetIsInjective(hom,true);
        SetIsSurjective(hom,true);
        # Now report back, it is an isomorphism:
        SetHomom(ri,hom);
        findgensNmeth(ri).method := FindKernelDoNothing;
        return Success;
    fi;

    # nothing more to do for us, C3C5 takes care of the rest!
    return NeverApplicable;
end);

RECOG.HomActionFieldAuto := function(data,el)
  local pos,y;
  if IsProjectiveMatrix(el) then
      el := Matrix(el);
  fi;
  y := data.cgen ^ el;
  pos := Position(data.c,y);
  if pos = fail then
      return fail;
  fi;
  return data.cyc^data.cc[pos];
end;

RECOG.HomCommutator := function(data,el)
  local y;
  if IsProjectiveMatrix(el) then
      el := Matrix(el);
  fi;
  y := Comm(data.x,el);
  if not RECOG.IsScalarMat(y) then
      return fail;
  fi;
  return ExtractSubMatrix(y,[1],[1]);
end;

#! @BeginChunk C3C5
#! This method implements the main case distinction of
#! <Cite Key="CNRD09" Where="Sections 6.3-6.7"/> for absolutely irreducible
#! projective groups after the immediate reducibility, subfield and
#! non-absolute-irreducibility tests have been dealt with elsewhere.
#!
#! It first constructs a subgroup <A>H</A> that behaves like a normal subgroup
#! of the derived group <M>G'</M>. The action of <A>H</A> on the natural module
#! then determines the reduction:
#! <List>
#! <Item>if <A>H</A> is absolutely irreducible, test for the subfield case
#! <M>C_5</M> as in Section 6.3 / Theorem 6.3;</Item>
#! <Item>if <A>H</A> is irreducible but not absolutely irreducible, compute
#! the semilinear <M>C_3</M> action as in Section 6.4 / Theorem 6.5;</Item>
#! <Item>if a nonscalar generator has only scalar commutators, use the scalar
#! homomorphism from Section 6.7 / Proposition 6.9;</Item>
#! <Item>if <A>H</A> is reducible, use Clifford-theoretic reductions via
#! homogeneous components or tensor decomposition, matching Sections 6.5
#! and 6.6.</Item>
#! </List>
#!
#! The method returns <K>Success</K> when one of these reductions is found,
#! <K>NeverApplicable</K> if the analysed subgroup witnesses that none of the
#! <M>C_3</M>/<M>C_5</M> branches applies, and <K>TemporaryFailure</K> in the
#! exceptional situation discussed at the end of Section 6.4 where the sampled
#! subgroup is too small to expose the correct endomorphism ring.
#! @EndChunk
BindRecogMethod("FindHomMethodsProjective", "C3C5",
"compute a normal subgroup of derived and resolve C3 and C5",
function(ri)
  # We assume that G acts absolutely irreducibly and that the matrix group
  # G cannot be realised over a smaller field. However, it might still be
  # C3 or C5. We see what we can do by computing a normal subgroup of
  # the derived subgroup...
  local G,H,HH,Hgens,a,b,basis,c,cc,cgen,collf,coms,conjgensG,cyc,deg,dim,
        f,g,gens,gensim,hom,homcomp,homs,homsimg,i,j,kro,m,newgens,nr,o,
        pos,pr,pr2,q,r,scalar,subdim,x,poss;

  G := Grp(ri);
  RECOG.SetPseudoRandomStamp(G,"C3C5");

  f := ri!.field;
  if not MTX.IsIrreducible(RECOG.MeataxeModule(ri)) then
      return NeverApplicable;     # not our case
  fi;
  dim := ri!.dimension;

  # First compute a few random commutators:
  coms := [];
  scalar := true;   # as we go, we check whether something is non-scalar
  # The computations below use representatives; G stays the domain of homs.
  for i in [1..10] do
      x := Comm(Matrix(PseudoRandom(G)),Matrix(PseudoRandom(G)));
      Add(coms,x);
      if not RECOG.IsScalarMat(x) then scalar := false; fi;
  od;
  # Let N to be the normaliser of Group(coms) in G, N is a normal subgroup
  # of G which is contained in G'.
  gens := GeneratorsOfGroup(RECOG.MatrixGrp(ri));
  if scalar then    # we highly suspect that G' is scalar, in this case,
                    # we want to find a non-scalar element such that the
                    # commutators with all generators are scalar, this
                    # gives us a reduction, regardless whether G' is in
                    # fact scalar or not!
      Info( InfoRecog, 3, "Suspect that G' is scalar, checking..." );
      i := 1;
      while RECOG.IsScalarMat(gens[i]) do
          i := i + 1;
      od;
      # It cannot happen that all matrices are scalar, because then
      # we would not be absolutely irreducible!
      # Now gens[i] is not central, since then the action would not
      # be absolutely irreducible!
      j := 1;
      while j <= Length(gens) do
          if j <> i then
              x := Comm(gens[i],gens[j]);
              if not RECOG.IsScalarMat(x) then
                  Add(coms,x);
                  scalar := false;
                  Info( InfoRecog, 3, "NO! G' is not scalar after all!" );
                  break;
              fi;
          fi;
          j := j + 1;
      od;
      if scalar then   # otherwise fall through and go on
          # gens[i] is not central but all Comm(gens[i],gens[j]) are.
          Info( InfoRecog, 2, "We found a homomorphism by commutators." );
          r := rec( x := gens[i] );
          gensim := List(gens,x->RECOG.HomCommutator(r,x));
          H := GroupWithGenerators(gensim);
          hom := GroupHomByFuncWithData(G,H,RECOG.HomCommutator,r);
          SetHomom(ri,hom);
          Setmethodsforimage(ri,FindHomDbMatrix);
          # Generators mapping trivially into the image already lie in the
          # kernel and should be handed to kernel recognition immediately.
          poss := Filtered([1..Length(gensim)],i->IsOne(gensim[i]));
          Append(gensN(ri),ri!.gensHmem{poss});
          findgensNmeth(ri).args[1] := 5;
          return Success;
      fi;
  fi;

  # Now we compute O(d*log(q)+log(d)) random elements of the normaliser in G
  # of the group generated by coms:
  pr2 := ProductReplacer(gens,rec(noaccu := true));
  pr := ProductReplacer(coms,rec(normalin := pr2));
  nr := Minimum(Maximum(5,QuoInt(dim*Log2Int(Size(f)),20)),40);
  Info(InfoRecog, 3, "C3C5: computing ", nr," generators for N...");
  Hgens := ShallowCopy(coms);
  for i in [1..nr] do
      Add(Hgens,Next(pr));
  od;
  H := GroupWithGenerators(Hgens);
  # Now H is with very high probability a subgroup of N which has the
  # same orbits as N on one-dimensional subspaces and thus the same
  # submodule lattice as N in the natural module.

  m := GModuleByMats(Hgens,f);

  # Here comes the great case distinction: We branch according to the
  # behaviour of m:
  if MTX.IsIrreducible(m) then
      # In this case m is either absolutely irreducible or not.
      # If so, C3 is impossible and we can test C5 for G, since H has lost
      # the "dirty scalars". If G is not C5, we fail.
      # If not, we know that G is C3 and this is exhibited by H. We
      # still can test for C5 if we wish.
      # So, we first test for C5 in either case and only if this does not
      # work we settle C3:

      if not IsPrimeField(f) then
          b := RECOG.BaseChangeForSmallestPossibleField(H,m);
          if b <> fail then   # Yes! N is realisable!
                Info(InfoRecog, 2, StringFormatted(
                     "Can conjugate H subgroup from GL({},{}) into GL({},{}).",
                     dim, f, dim, b.field));
                # Now do base change for generators of G:
              newgens := List(gens,x->b.t*x*b.ti);
              r := RECOG.ScalarsToMultiplyIntoSmallerField(newgens,f);
              if r <> fail then   # Yes again! This works!
                  Info(InfoRecog, 2, StringFormatted(
                       "Conjugating group from GL({},{}) into GL({},{}).",
                       dim, f, dim, r.field));

                  # Set up an isomorphism:
                  b.ranges := Immutable([ [ 1 .. dim ] ]);
                  H := GroupWithGenerators(List(newgens,
                           x -> ProjectiveMatrixNC(x, b.ranges)));
                  hom := GroupHomByFuncWithData(G,H,
                           RECOG.HomDoBaseAndFieldChange,b);
                  # Now report back, it is an isomorphism, because this is a
                  # projective method:
                  SetHomom(ri,hom);
                  findgensNmeth(ri).method := FindKernelDoNothing;
                  return Success;
              fi;
          fi;
      fi;
      # We now know that G is not C5!
      Info(InfoRecog, 2, "G is not C5 (subfield).");

      # Check whether m is not absolutely irreducible, then G is C3,
      # otherwise not!
      if MTX.IsAbsolutelyIrreducible(m) then
          # We fail, G is neither C3 nor C5, and we do not find a way
          # for any reduction using H:
          Info(InfoRecog, 2, "G is not C3 (semilinear).");
          return NeverApplicable;
      fi;

      # Now G is C3, so we have to compute the action of G on the
      # centralising matrices of H!

      c := [MTX.FieldGenCentMat(m)];
      deg := MTX.DegreeSplittingField(m) / DegreeOverPrimeField(f);
      # The centralising field C is a field extension of f if this
      # degree, thus, Gal(C/f) is cyclic of order deg, generated
      # by the Frobenius automorphism mapping x -> x^|f|.
      q := Size(f);
      for i in [1..deg-1] do
          c[i+1] := c[i]^q;
      od;
      cc := [0..deg-1];
      cgen := c[1];
      SortParallel(c,cc);
      gensim := [];
      cyc := PermList(Concatenation([2..deg],[1]));
      for g in gens do
          x := cgen^g;
          pos := Position(c,x);
          if pos = fail then   # something is wrong!
              Info(InfoRecog, 1, "Sudden failure, G should be C3 but isn't! ",
                                 "C3C5 gives up for the moment." );
              return TemporaryFailure;
          fi;
          Add(gensim,cyc^cc[pos]);
      od;
      # Generators with trivial field-automorphism action are kernel elements
      # and help avoid recognizing only a proper subgroup of that kernel.
      poss := Filtered([1..Length(gensim)], i -> IsOne(gensim[i]));
      Append(gensN(ri), ri!.gensHmem{poss});
      Info(InfoRecog, 2, StringFormatted(
           "G is C3, found action as field auts of size {}.", deg));
      HH := GroupWithGenerators(gensim);
      hom := GroupHomByFuncWithData(G,HH,RECOG.HomActionFieldAuto,
                  rec( c := c,cc := cc,cgen := cgen, cyc := cyc ) );
      SetHomom(ri,hom);
      Setmethodsforimage(ri,FindHomDbPerm);
      return Success;

      # The kernel will be semilinear directly, however, we have to
      # run the MeatAxe again, so give no hint!

  else   # m is reducible
      # In this case we find a reduction, however, there are 2 different
      # cases (since H is supposed to behave like N, we can use Clifford's
      # theorem):
      #   - there is more than one homogeneous component:
      #     then we act with G on them, the kernel will be reducible
      #   - there is exactly one homogeneous component and the dimension
      #     of the irreducible H-submodule is more than 1:
      #     then we find a tensor decomposition
      # Note that this dimension is >1 since we have ruled out H to
      # be scalar already!
      collf := MTX.CollectedFactors(m);
      if Length(collf) = 1 then    # only one homogeneous component!
          if MTX.Dimension(collf[1][1]) = 1 then
              ErrorNoReturn("This should never have happened (2), tell Max.");
              # This should have been caught by the scalar test above.
          fi;
          Info(InfoRecog, 2, "Restriction to H is homogeneous.");
          if not MTX.IsAbsolutelyIrreducible(collf[1][1]) then
              # This random normalizer witness is  inconsistent, so C3C5 gives up for now.
              Info(InfoRecog, 1, "C3C5 found a homogeneous restriction whose ",
                                 "factor is not absolutely irreducible.");
              return TemporaryFailure;
          fi;
          homs := MTX.Homomorphisms(collf[1][1],m);
          basis := Concatenation(homs);
          ConvertToMatrixRep(basis,f);
          subdim := MTX.Dimension(collf[1][1]);
          r := rec(t := basis, ti := basis^-1, field := f,
                   blocksize := MTX.Dimension(collf[1][1]));
          # Note that we already checked for semilinear, so we know that
          # the irreducible N-submodule is absolutely irreducible!
          # Now we believe to have a tensor decomposition:
          conjgensG := List(gens,x->r.t * x * r.ti);
          kro := List(conjgensG,g->RECOG.IsKroneckerProduct(g,r));
          if not ForAll(kro, k -> k[1]) then
              Info(InfoRecog, 1, "VERY, VERY, STRANGE!");
              Info(InfoRecog, 1, "False alarm, was not a tensor decomposition.");
              ErrorNoReturn("This should never have happened (3), tell Max.");
          fi;

          H := GroupWithGenerators(List(conjgensG, x -> ProjectiveMatrixNC(x,
                   Immutable([ [ 1 .. dim ] ]))));
          r.stamp := "C3C5";
          hom := GroupHomByFuncWithData(G,H,RECOG.HomDoBaseChange,r);
          SetHomom(ri,hom);

          # Hand down information:
          InitialDataForImageRecogNode(ri).blocksize := r.blocksize;
          InitialDataForImageRecogNode(ri).generatorskronecker := kro;
          AddMethod(InitialDataForImageRecogNode(ri).hints,
                    FindHomMethodsProjective.KroneckerProduct,
                    4000);
          # This is an isomorphism:
          findgensNmeth(ri).method := FindKernelDoNothing;
          return Success;
      fi;
      Info(InfoRecog, 2, StringFormatted(
           "Using action on the set of homogeneous components ({} elements)...",
           Length(collf)));
      # Now find a homogeneous component to act on it:
      homs := MTX.Homomorphisms(collf[1][1],m);
      homsimg := BasisVectors(Basis(VectorSpace(f,Concatenation(homs))));
      homcomp := RECOG.MutableCopyMatOverField(homsimg,f);
      TriangulizeMat(homcomp);
      o := Orb(RECOG.MatrixGrp(ri),homcomp,
               RECOG.OnSubspacesByCanonicalBasisOverField(f),
               rec(storenumbers := true));
      Enumerate(o);
      a := OrbActionHomomorphism(RECOG.MatrixGrp(ri),o);
      SetHomom(ri,RECOG.HomOnRepresentatives(ri,a));
      Setmethodsforimage(ri,FindHomDbPerm);
      Setimmediateverification(ri,true);

      return Success;

  fi;
end);
