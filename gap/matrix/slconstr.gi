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
##  Peter Brooksbank's code for constructive SL and PSL recognition.
##
##  The function SLCR.FindHom can be used to find a constructive isomorphism
##  from a group G to an SL(d,q), provided one knows d and q.
##
#############################################################################

SLCR := rec();

#############################################################################
##
## The identity and equality tests of the black-box group. A projective node
## tests modulo scalars: then the code recognises PSL(d,q) in every cover,
## including those that are no quotients of SL(d,q), like 4_1.L3(4). The
## tests are global, not arguments of every function; SLCR.FindHom and
## SLCR.SLSLPbb set them through SLCR.CallWithTests.
SLCR.IsOne := IsOne;
SLCR.IsEqual := \=;

# Calls func with the tests set to isone and isequal
SLCR.CallWithTests := function(isone, isequal, func, args)
    local oldisone, oldisequal, res;
    oldisone := SLCR.IsOne;
    oldisequal := SLCR.IsEqual;
    SLCR.IsOne := isone;
    SLCR.IsEqual := isequal;
    res := CallFuncList(func, args);
    SLCR.IsOne := oldisone;
    SLCR.IsEqual := oldisequal;
    return res;
end;

SLCR.Position := {list, x} -> PositionProperty(list, y -> SLCR.IsEqual(y, x));
SLCR.IsCentral := {G, x} ->
    ForAll(GeneratorsOfGroup(G), g -> SLCR.IsEqual(g * x, x * g));

##################################
### routines for handling SLPs ###
##################################
SLCR.ProdProg := {slp1, slp2} -> ProductOfStraightLinePrograms(slp1, slp2);

###############################
SLCR.PowerProg := {slp, n} ->
    CompositionOfStraightLinePrograms(StraightLineProgram([[1, n]], 1), slp);

################################
SLCR.InvProg := slp -> SLCR.PowerProg(slp, -1);

################################
SLCR.OneProg := data -> StraightLineProgram([[1, 0]], Length(data.gens));

#############################################################################
##
## Layout of data.gens (see SLCR.AttachSLNewgens): for base = SLCR.QBase(d, j,
## e), data.gens[base + k] is the transvection of Q with entry rho^(k-1) at
## position (d, j); for base = SLCR.QgammaBase(d, j, e), the one of Qgamma at
## position (j, d).
SLCR.QBase := {d, j, e} -> ((d-1)*(d-2) + j-1)*e;
SLCR.QgammaBase := {d, j, e} -> ((d-1)^2 + j-1)*e;

#############################################################################
##
#F SLCR.FieldElmProg( <data>, <base>, <a> )
##
## SLP for the product of the data.gens[base+k]^c[k], where c is the
## coefficient vector of the nonzero <a> in the basis 1, rho, ..., rho^(e-1)
SLCR.FieldElmProg := function(data, base, a)
    local c;
    c := data.FB[LogFFE(a, Z(data.prime^data.power)) + 1];
    return StraightLineProgram(
        [Concatenation(List(PositionsProperty(c, x -> x <> 0), k -> [base + k, c[k]]))],
        Length(data.gens));
end;

## SLPs for the transvections with entry <a> at position (d, j) in Q and (j, d)
## in Qgamma
SLCR.QProg := {data, d, j, a} ->
    SLCR.FieldElmProg(data, SLCR.QBase(d, j, data.power), a);
SLCR.QgammaProg := {data, d, j, a} ->
    SLCR.FieldElmProg(data, SLCR.QgammaBase(d, j, data.power), a);

##############################################################################
## TODO Find and input the appropriate reference for this                   ##
## This is the implementation of the Kantor-Seress algorithm for PSL(d,q)   ##
##                                                                          ##
##############################################################################

##############################################################################
##
#F SLCR.BoundedOrder( <elt>, <power>, <primes> )
##
## This is a subroutine needed in the sequel which takes as input an element
## $r$ and a positive integer $n$ such that $r^n=1$ and will return
## the flag "true" if and only if $n$ is the order of $r$.

SLCR.BoundedOrder := {r, n, primes} ->
    ForAll(primes, l -> not SLCR.IsOne(r^(n/l)));

###########################################################################
##
#F SLCR.FirstImage( <list>, <f>, <prop> )
##
## The first f(x), x in <list>, satisfying <prop>, or fail. Unlike
## First(List(list, f), prop), it evaluates f only up to that x.

SLCR.FirstImage := function(list, f, prop)
    local x, y;
    for x in list do
        y := f(x);
        if prop(y) then
            return y;
        fi;
    od;
    return fail;
end;

###########################################################################
##
#F SLCR.NtoPadic( <prime> , <power>, <number> )
##
## Writes a number 0 <= n < p^e in base p

SLCR.NtoPadic := {p, e, n} ->
    List([0..e-1], j -> (QuoInt(n, p^j) mod p)*Z(p)^0);

###########################################################################
##
#F SLCR.PadictoN( <prime> , <power>, <vector> )
##
## Writes a vector in GF(p)^e as a number 0 <= n < p^e

SLCR.PadictoN := {p, e, vector} ->
    Sum([1..e], j -> p^(j-1)*IntFFE(vector[j]));

##############################################################################
##
#F SLCR.AppendTran( <H>, <x>, <p> )
##
## The idea here is that $H$ is a proper subgroup (subspace) of a transvection
## group $T$. $x$ is a verified element of $T$, and
## $dim$ is the dimension of the new subspace of $T$ spanned by $H$ and $x$.
## The subroutine will return this new $H$ and alter the vectors of its elms.

SLCR.AppendTran := function(H, x, p)
    local new, length, tau, i, j, y;
    tau := One(x);
    length := Length(H);
    for i in [1..p-1] do
        tau := tau * x;
        for j in [1..length] do
            y := H[j];
            new := y * tau;
            Add(H, new);
        od;
    od;
end;

#############################################################################
##
#F SLCR.MatrixOfEndo( <elem.ab.subgp>, <prime>, <dimension>, <automorph> )
##
## Computes the matrix of the linear transformation $s$
## in terms of ## the standard basis of $T$. The routine assumes
## that $T$ is listed in the order as in SLCR.AppendTran.
## $|T|=p^e$

SLCR.MatrixOfEndo := function(T, p, e, s)
    local i, j, matrixofs;
    # construct the matrix of the conjugation by s
    matrixofs := [];
    for i in [0 .. e-1] do
        # the basis vectors of T are in positions p^i + 1
        j := SLCR.Position(T, T[p^i + 1]^s);
        if j = fail then
            return fail;
        fi;
        Add(matrixofs, SLCR.NtoPadic(p, e, j-1));
    od;
    return matrixofs;
end;

############################################

SLCR.extractgen := function(matrixofs, endo, p, e, weights, limit)
    local conj, j, temp, ans, k;
    conj := IdentityMat(e, GF(p));
    for j in [0..limit-1] do
        temp := ListWithIdenticalEntries(e, 0*Z(p));
        ans := ShallowCopy(temp);
        ans[1] := Z(p)^0;
        for k in [1..e-1] do
            ans := ans*conj*endo;
            temp := ShallowCopy(temp);
            temp[1] := temp[1] + weights[e+1-k];
            temp := temp*conj*endo;
        od;
        ans := ans*conj*endo;
        temp := ShallowCopy(temp);
        temp[1] := temp[1] + weights[1];
        if ans = temp then
            return j;
        fi;
        conj := conj*matrixofs;
    od;
    return limit;
end;

##############################################################################
##
#F SLCR.FindGoodElement ( <bbgroup> , <prime> , <power> , <dim> , <limit> )
##
## This function will take as input a bbgroup which is somehow known to be
## isomorphic to $SL(d,q)$ or $PSL(d,q)$ where $q=p^e$. The function will
## (if anything) output a bbgroup element r of order p*ppd#(p;e(d-2)).

SLCR.FindGoodElement := function(bbg, p, e, d, limit)
    local r, q, v, primes, z, i, a, c, w, phi, psi;
    q := p^e;
    if d = 3 and q = 4 then
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            if SLCR.IsOne(r^12) and not SLCR.IsOne(r^6) then
                Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                return r^6;
            fi;
            i := i+1;
        until i = limit;
    elif d = 3 and q = 2 then
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            if SLCR.IsOne(r^4) then
                if SLCR.IsOne(r^2) then
                    Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                    return r;
                else
                    Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                    return r^2;
                fi;
            fi;
            i := i+1;
        until i = limit;
    else
        z := p^(e*(d-2))-1;
        primes := PrimeDivisors(e*(d-2));

        psi := 1;
        phi := z;
        if e*(d-2) > 1 then
            for c in primes do
                a := Gcd(phi, p^(e*(d-2)/c)-1);
                while a > 1 do
                    psi := a*psi;
                    phi := phi/a;
                    a := Gcd(phi, a);
                od;
            od;
        fi;
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            v := r^p;
            if SLCR.IsOne(v^z) and not SLCR.IsOne(r^z) then
                if d = 3 then
                    # SLCR.SL3DataStructure needs only that r^z is a
                    # transvection. Write r = s*u with s semisimple and
                    # u <> 1 unipotent, commuting. If v^3 <> 1, then s is
                    # not central, so u is a transvection, and so is
                    # r^z = u^z. This holds in SL(3,q) and in PSL(3,q).
                    # The ppd condition below can be impossible in
                    # PSL(3,q): for q = 25, the 3-part of q-1 is central.
                    if not SLCR.IsOne(v^3) then
                        Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                        return r;
                    fi;
                elif p = 2 and e*(d-2) = 6 then
                    if (not SLCR.IsOne(v^7) and not SLCR.IsOne(v^9)) or
                       (not SLCR.IsOne(v^3) and SLCR.IsOne(v^9)) then
                        Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                        return r;
                    fi;
                elif e*(d-2) = 2 and p+1 = 2^Log(p+1, 2) then
                    # p is Mersenne prime
                    w := 2*z/2^PValuation(z, 2);
                    if not SLCR.IsOne(v^w) then #4/|v|
                        Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                        return r;
                    fi;
                elif not SLCR.IsOne(v^psi) then
                    Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                    return r;
                fi;
            fi;

            i := i + 1;
        until i = limit;
    fi; # the big loop with cases

    return fail;
end;

##############################################################################
##
#F SLCR.SL4FindGoodElement ( <bbgroup> , <prime> , <power> , <limit> )
##
## This function will take as input a bbgroup which is somehow known to be
## isomorphic to $SL(4,q)$ or $PSL(4,q)$ where $q=p^e$. The function will
## (if anything) output a bbgroup element r of order p*ppd#(p;2e).

SLCR.SL4FindGoodElement := function(bbg, p, e, limit)
    local r, q, i;
    q := p^e;
    if q = 2 then
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            if SLCR.IsOne(r^6) and not SLCR.IsOne(r^3) and not SLCR.IsOne(r^2) then
                Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                return r;
            fi;
            i := i+1;
        until i = limit;
    elif q = 3 then
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            if SLCR.IsOne(r^12) and not SLCR.IsOne(r^4) and not SLCR.IsCentral(bbg, r^6) then
                Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                return r;
            fi;
            i := i+1;
        until i = limit;
    elif q = 5 then
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            r := r^4;
            if SLCR.IsOne(r^15) and not SLCR.IsOne(r^3) and not SLCR.IsOne(r^5) then
                Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                return r;
            fi;
            i := i+1;
        until i = limit;
    elif q = 9 then
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            r := r^8;
            if SLCR.IsOne(r^15) and not SLCR.IsOne(r^3) and not SLCR.IsOne(r^5) then
                Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                return r;
            fi;
            i := i+1;
        until i = limit;
    elif q = 17 then
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            r := r^16;
            if SLCR.IsOne(r^153) and not SLCR.IsOne(r^9) and not SLCR.IsOne(r^17) then
                Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                return r;
            fi;
            i := i+1;
        until i = limit;
    else
        i := 1;
        repeat
            r := PseudoRandom(bbg);
            if SLCR.IsOne(r^(p*(q^2-1))) and not SLCR.IsOne(r^(q^2-1))
               and not SLCR.IsOne(r^(8*p*(q+1)))
               and not SLCR.IsOne(r^(p*(q-1))) then
                Info(InfoRecog, 3, "SLCR.FindGoodElement with i=", i, "  limit=", limit);
                return r;
            fi;
            i := i+1;
        until i = limit;
    fi;
    return fail;
end;

###############################################################################
##
#F SLCR.CommutesWith( <a>, <b> )
##
## Returns true if and only if <a> and <b> commute. Cheaper than
## SLCR.IsOne(Comm(a, b)).

SLCR.CommutesWith := {a, b} -> SLCR.IsEqual(a*b, b*a);

#############################################################################
##
#F SLCR.SL2Search ( <bbgroup> , <prime> , <power> [, <transvection> ] )
##
## This function will take as input a bbgroup known to be isomorphic to
## $PSL(2,q)$ for known $q=p^e$ and will output an element of order $p$
## and one of order q-1 or (q-1)/(2,q-1) with
## probability at least 0.94.
## We may already have a transvection in the input

SLCR.SL2Search := function(arg)
    local bbg, p, e, r, m, primes, count, out;
    bbg := arg[1];
    p := arg[2];
    e := arg[3];
    out := rec();
    if Length(arg) = 4 then
        out.tran := arg[4];
    fi;
    primes := PrimeDivisors(p^e - 1);
    m := 6*(p^e);
    count := 1;

    while count < m do
        r := PseudoRandom(bbg);
        if not SLCR.IsOne(r) then
            if not IsBound(out.tran) and SLCR.IsOne(r^p) then
                out.tran := r;
            fi;
            if not IsBound(out.gen) then
                if p = 2 then
                    if SLCR.IsOne(r^(p^e-1)) and
                       SLCR.BoundedOrder(r, p^e-1, primes) then
                        out.gen := r;
                    fi;
                elif p^e mod 4 = 3 then
                    # enough to find r of order (q-1)/2
                    r := r*r;
                    primes := Difference(primes, [2]);
                    if SLCR.IsOne(r^((p^e-1)/2)) and
                       SLCR.BoundedOrder(r, (p^e-1)/2, primes) then
                        out.gen := r;
                    fi;
                else
                    if SLCR.IsOne(r^(p^e-1)) and
                       SLCR.BoundedOrder(r, p^e-1, primes) then
                        out.gen := r;
                    elif SLCR.IsOne(r^((p^e-1)/2)) and
                         SLCR.BoundedOrder(r, (p^e-1)/2, primes) and
                         not SLCR.IsCentral(bbg, r^((p^e-1)/4)) then
                        out.gen := r;
                    fi;
                fi; # p=2
            fi; # IsBound(out.gen)
        fi; # not SLCR.IsOne(r)
        count := count+1;
        if IsBound(out.tran) and IsBound(out.gen) then
            return out;
        fi;
    od;
    return fail;
end;

##############################################################################
##
#F SLCR.ConstructTranGroup( <bbgroup> , <tran> , <prime> , <power> )
##
## Given a bbgroup purportedly isomorphic to $SL(2,q)$ or $PSL(2,q)$ where
## q=p^e, this will return the full transvection group $T$ containing $tran$
## or report failure. In the case that bbgroup is what it should be, then
## success is highly probable.
##
SLCR.ConstructTranGroup := function(bbg, tran, p, e)
    local t, H, m, x, count, tau, i;
    t := tran;
    m := 128*(p^e+1)*e;
    #initialize output lists
    H := [One(bbg)];
    tau := One(bbg);
    for i in [1..p-1] do
        tau := tau*t;
        Add(H, tau);
    od;
    count := 1;
    while count < m do
        x := t^PseudoRandom(bbg);
        if not SLCR.CommutesWith(x, t) then
            count := count+1;
        elif SLCR.Position(H, x) <> fail then
            count := count+1;
        else
            SLCR.AppendTran(H, x, p);
            count := count+1;
        fi;
        if Length(H) = p^e then
            return H;
        fi;

    od;
    return fail;
end;

##########################################################################
##
#F SLCR.Dislodge( <bbgroup> , <trangroup> )
##
## returns a generator of $G$ which does not normalize $T$, or fail

SLCR.Dislodge := function(bbg, T)
    local t;
    t := T[2];
    return First(GeneratorsOfGroup(bbg), gen -> not SLCR.CommutesWith(t^gen, t));
end;

###########################################################################
##
#F SLCR.Standardize( <trangroup>, <conj>, <gen> )
##
## We found <gen> in SLCR.SL2Search to be an element of order $(q-1)$ or $(q-1)/2$
## <gen> will normalize two transvection groups (conjugates of $T$). We wish
## to conjugate <gen> to an $s$ which will normalize $T$ and $T^<conj>$.

SLCR.Standardize := function(T, j, s)
    local fixed, out, t, sinv, firstconj, ytos, y, u, z, c;
    t := T[2];
    out := rec();
    sinv := s^(-1);
    firstconj := sinv*t*s;
    if SLCR.CommutesWith(firstconj, t) then
        out.gen := s;
        for u in T do
            y := t^(j*u);
            ytos := sinv*y*s;
            if SLCR.CommutesWith(y, ytos) then
                out.conj := j*u;
                return out;
            fi;
        od;
        return fail;
    else
        fixed := [];
        for u in T do
            if Length(fixed) < 2 then
                y := t^(j*u);
                ytos := sinv * y * s;
                if SLCR.CommutesWith(y, ytos) then
                    Add(fixed, u);
                fi;
            fi;
        od;
        if Length(fixed) < 2 then
            return fail;
        fi;
        c := (j*fixed[1])^(-1);
        out.gen := s^c;
        z := j * fixed[2];
        out.conj := z * c;
        return out;
    fi;
end;

#############################################################################
##
#F SLCR.SL2ReOrder( <bbgroup> , <trangroup> , <s> , <j> , <prime> , <power> )
##
## The idea of this subroutine is to reorder $T$ and more importantly, the
## permutation domain $Y$, so as to be compatible with our labelling of the
## projective line $PG(1)$. This will then enable us to determine up to
## scalar, the matrix image of an $x$ in our bbgroup.

SLCR.SL2ReOrder := function(bbg, T, s, j, p, e)
    local auto, newT, Tgamma, B, images, matrixofs, matrixofpow, row, count,
          autom, setofimages, position, good, stop, pow, conj, weights, rho,
          tnew, t, u, i;
    t := T[2];
    # handle the case of prime field first
    if e = 1 then
        auto := x -> x^IntFFE(Z(p));
    else
        rho := PrimitiveRoot(GF(p^e));
        B := [];
        for i in [1..e] do
            B[i] := rho^(i-1);
        od;
        B := Basis(GF(p^e), B);
        weights := Coefficients(B, rho^e);

        #first we define the correct automorphism of $T$
        matrixofs := SLCR.MatrixOfEndo(T, p, e, s);
        if matrixofs = fail then
            return fail;
        fi;
        if p mod 2 = 1 then
            # list and order the images of t under s
            setofimages := BlistList([1..p^e], []);
            row := [Z(p)^0];
            for i in [2 .. e] do
                row[i] := 0*Z(p);
            od;
            images := [row];
            setofimages[1] := true;
            for i in [1 .. (p^e - 3)/2] do
                images[i+1] := images[i] * matrixofs;
                setofimages[SLCR.PadictoN(p, e, images[i+1])] := true;
            od;

            # find an endomorphism which does not fix the list images
            stop := false;
            count := 0; # 30 tries for an event with prob ~ 1/2
            repeat
                i := Random([1..Length(images)]);
                autom := ShallowCopy(images[i]);
                autom[1] := autom[1] + Z(p)^0;
                position := SLCR.PadictoN(p, e, autom);
                if position > 0 and not setofimages[position] then
                    stop := true;
                fi;
                count := count + 1;
            until stop or count = 30;
            if count = 30 then
                return fail;
            fi;

            matrixofpow := matrixofs^(i-1);
            pow := s^(i-1);

            good := SLCR.extractgen(matrixofs, matrixofpow+IdentityMat(e, GF(p)),
                                    p, e, weights, (p^e-1)/2);
            if good = (p^e - 1)/2 then
                return fail;
            fi;
            conj := s^good;

            auto := function(x)
                local firstconj;
                firstconj := x^conj;
                return firstconj*(firstconj^pow);
            end;
        else # case of p=2
            good := SLCR.extractgen(matrixofs, IdentityMat(e, GF(p)), p, e, weights, p^e-1);
            if good = p^e-1 then
                return fail;
            fi;
            conj := s^good;
            auto := x -> x^conj;
        fi; # p mod 2 = 1
    fi; # e = 1

    #now re-order according to auto

    newT := [One(bbg), t];
    Tgamma := [One(bbg), t^j];
    tnew := t;
    for i in [1..p^e-2] do
        tnew := auto(tnew);
        Add(newT, tnew);
        Add(Tgamma, tnew^j);
    od;

    # shift Tgamma so that the first nontriv. element is mapped to
    # [[1,1],[0,1]]
    # what we do below is to compute the label of the point alpha^Tgamma[2]
    # and replace Tgamma[2] by an element of its transvection group
    u := newT[2]^Tgamma[2];
    i := PositionProperty(newT, x -> SLCR.CommutesWith(Tgamma[2]^x, u), 1);
    if i = fail then
        return fail;
    elif i > 2 then
        Tgamma := Concatenation([One(bbg)], Tgamma{[i..p^e]}, Tgamma{[2..i-1]});
    fi;
    return rec(trangp := newT, trangpgamma := Tgamma);
end;

#############################################################################
##
#F SLCR.SLSprog( <data>, <dim> )
##
## The output is a straight-line program to an element which
## is almost the identity matrix of dimension d, but
## upper left corner = rho^(-1), lower right corner = rho

SLCR.SLSprog := function(data, d)
    local e, rho, srslp, trslp, s1, t1, jslp;
    e := data.power;
    rho := Z(data.prime^e);
    srslp := SLCR.QProg(data, d, 1, rho);
    trslp := SLCR.QgammaProg(data, d, 1, -rho^(-1));
    s1 := SLCR.QBase(d, 1, e) + 1;
    t1 := SLCR.QgammaBase(d, 1, e) + 1;
    jslp := StraightLineProgram([[s1, -1, t1, 1, s1, -1]], Length(data.gens));
    return SLCR.ProdProg(SLCR.ProdProg(srslp, trslp), SLCR.ProdProg(srslp, jslp));
end;

############################################################################
##
#F SLCR.EqualPoints( <x>, <y>, <Qalpha> )
##
## The most commonly used application of this routine will be to decide
## whether $Q(alpha)^x=Q(alpha)^y$, but it can also be used to determine
## whether or not an element of G normalizes Q. Note that this test can
## be used in any dimension without specification; d=|Qalpha|+1.

SLCR.EqualPoints := function(x, y, Qalpha)
    local g, yinv;
    g := Qalpha[1]^x;
    yinv := y^(-1);
    return ForAll(Qalpha, a -> SLCR.CommutesWith(g, yinv*a*y));
end;

############################################################################
##
#F SLCR.IsOnAxis( <x>, <Qalpha>, <Q> )
##
## Tests whether the <point> $Q(alpha)^x$ is <on> the hyperplane $Q$.

SLCR.IsOnAxis := function(x, Qalpha, Q)
    local g;
    g := Qalpha[1]^x;
    return ForAll(Q, a -> SLCR.CommutesWith(Comm(g, a), a));
end;

###########################################################################
##
#F SLCR.IsInQ( <x>, <Q> )
##
## This is a simple test to see if a given element is in Q. It can also be
## used to test whether such is in a conjugate of Qa if needed.

SLCR.IsInQ := {x, Q} -> ForAll(Q, y -> SLCR.CommutesWith(x, y));

############################################################################
##
#F SLCR.SLConjInQ( <bbg>, <y>, <Qgamma>, <Q>, <Tgamma>, <T>, <something>, <p>, <e>, <IsList> )
##
## Finds an element of Q conjugating $Q(gamma)$ to $Q(gamma)^y$ whenever
## these points are not on Q.
## Qgamma and Q are given by GF(q)-bases
## <something> is the concatenation of GF(p)-bases of the transvection
## groups in Q (if we are in 3.3, and no nice basis yet) or the conjugating
## element c (if we are after 3.4)
## we consider only the case conjugating Q(gamma) to somewhere

SLCR.SLConjInQ := function(bbg, y, Qgamma, Q, Tgamma, T, j, p, e, boolean)
    local U, c, a0, z, b, jj, i, k, normalizesQ;
    # handle trivial case
    if SLCR.EqualPoints(One(bbg), y, Qgamma) then
        return One(bbg);
    fi;
    normalizesQ := x -> SLCR.EqualPoints(One(bbg), x, Q);
    a0 := Qgamma[1];
    if not SLCR.EqualPoints(y, y*a0, Qgamma) then
        b := Qgamma[1]^y;
        z := SLCR.FirstImage(Tgamma, t -> b^t, normalizesQ);
        if z <> fail and SLCR.IsInQ(z, Q) then
            b := Qgamma[2]^y;
            z := SLCR.FirstImage(Tgamma, t -> b^t, normalizesQ);
        fi;
    else # a0 normalizes Qgamma^y
        c := SLCR.FirstImage(Qgamma, a -> Comm(a0, a^y), x -> not SLCR.IsOne(x));
        if c = fail then
            return fail;
        fi;
        z := SLCR.FirstImage(Tgamma, t -> c * t, normalizesQ);
    fi;
    if z = fail then
        return fail;
    fi;

    i := PositionProperty(Q, a -> not SLCR.CommutesWith(a, z));
    if i = fail then
        return fail;
    fi;

    if not boolean then
        # we are at the construction of L
        U := [One(bbg)];
        for k in [e*(i-1)+1 .. e*i] do
            SLCR.AppendTran(U, j[k], p);
        od;
    else
        # j is a conjugating element
        jj := j^(i-1);
        U := [One(bbg)];
        for k in [2..e+1] do
            SLCR.AppendTran(U, T[k]^jj, p);
        od;
    fi;

    # in any case, U is the listing of the trans group in Q not commuting
    # with z
    return SLCR.FirstImage(U, a -> Comm(a, z), u -> SLCR.EqualPoints(u, y, Qgamma));
end;

############################################################################
#F SLCR.SLLinearCombQ(<trangp>, <transv>, <c>, <dim>, <w>)
## <trangp> is the listed transvection group in <Q>
## t21, c as in section 3.4.1
## <w> is the vector to decompose
## to apply the routine in Qgamma, we need the inverse transpose of <transv>

SLCR.SLLinearCombQ := function(T, t21, c, d, w)
    local cinv, wconj, copyw, cpower, coord, i, k, vec, q, rho;
    cinv := c^(-1);
    q := Length(T);
    rho := Z(q);
    wconj := w;
    copyw := w;
    cpower := c;
    vec := [];
    for i in [2..d-1] do
        coord := Comm(wconj, t21);
        k := SLCR.Position(T, coord);
        if k = fail then
            return fail;
        elif k = 1 then
            vec[i] := 0*rho;
        else
            vec[i] := rho^(k-2);
        fi;
        # divide out component just found and get next component into position
        wconj := wconj * cinv * coord^(-1) * c;
        wconj := c * wconj * cinv;
        copyw := copyw * (coord^cpower)^(-1);
        cpower := cpower * c;
    od;

    # find the coordinate of the first component
    k := SLCR.Position(T, copyw);
    if k = fail then
        return fail;
    elif k = 1 then
        vec[1] := 0*rho;
    else
        vec[1] := rho^(k-2);
    fi;
    return vec;
end;

#########################################################################
##
#F SLCR.SLSLP ( <data structure for bbg>, <bbg element or matrix>, <dimension> )
##
## writes a straight-line program reaching the given element
## of the natural matrix representation from the
## generators in the data structure

SLCR.SLSLP := function(data, x, d)
    local q, W, leftslp, rightslp, i, j, k, sprog, a;

    q := data.prime^data.power;

    if not IsOne(Determinant(x)) then
        return fail;
    fi;
    leftslp := SLCR.OneProg(data);
    rightslp := SLCR.OneProg(data);
    # in leftslp, we collect an slp for the INVERSE of the matrix
    # we multiply with from the left.
    # in rightslp we collect an slp for the right multiplier matrix
    W := List(x, ShallowCopy);
    for i in [0..d-2] do
        # put non-zero element in lower right corner
        if IsZero(W[d-i,d-i]) then
            j := First([1..d-i], a -> not IsZero(W[a,d-i]));
            leftslp := SLCR.ProdProg(leftslp, SLCR.QProg(data, d-i, j, Z(q)^0));
            for k in [1..d-i] do
                W[d-i,k] := W[d-i,k] - W[j,k];
            od;
        fi;
        # clear last column
        for j in [1..d-i-1] do
            if not IsZero(W[j,d-i]) then
                # a is the nontriv element of the multiplying matrix
                a := -W[j,d-i]/W[d-i,d-i];
                leftslp := SLCR.ProdProg(leftslp, SLCR.QgammaProg(data, d-i, j, -a));
                for k in [1..d-i] do
                    W[j,k] := W[j,k] + a * W[d-i,k];
                od;
            fi; # not IsZero(W[j,d-i])
        od;
        # clear last row
        for j in [1..d-i-1] do
            if not IsZero(W[d-i,j]) then
                # a is the nontriv element of the multiplying matrix
                a := -W[d-i,j]/W[d-i,d-i];
                # no inverse is taken here
                rightslp := SLCR.ProdProg(rightslp, SLCR.QProg(data, d-i, j, a));
                for k in [1..d-i] do
                    W[k,j] := W[k,j] + a * W[k,d-i];
                od;
            fi;
        od;
    od; # i-loop
    # now we have a diagonal matrix
    for i in [0 .. d-2] do
        if not IsOne(W[d-i,d-i]) then
            k := LogFFE(W[d-i,d-i], Z(q));
            sprog := SLCR.PowerProg(data.sprog[d-i], k);
            leftslp := SLCR.ProdProg(leftslp, sprog);
        fi;
    od;
    rightslp := SLCR.InvProg(rightslp);
    return SLCR.ProdProg(leftslp, rightslp);
end;

#########################################################################
##
#F SLCR.SLSLPbb ( <data structure for bbg>, <bbg element or matrix>,
#                 <dimension> )
##
## writes a straight-line program reaching the given element of the
## black-box group from the
## generators in the data structure

SLCR.SLSLPbb := function(data, x, d)
    local p, e, q, bbg, W, rightslp, i, j, gens, xinv, Q, Qgamma, y, u, vec,
          mat, det, exp, slprog, smat, slp, W2, gcd, centprog;

    if IsBound(data.isone) and not IsIdenticalObj(SLCR.IsOne, data.isone) then
        return SLCR.CallWithTests(data.isone, data.isequal, SLCR.SLSLPbb,
                                  [data, x, d]);
    fi;

    p := data.prime;
    e := data.power;
    q := p^e;
    gens := data.gens;
    bbg := data.bbg;

    rightslp := SLCR.OneProg(data);
    xinv := x^(-1);
    Q := List([1..d-1], j -> gens[SLCR.QBase(d, j, e) + 1][1]);
    Qgamma := List([1..d-1], j -> gens[SLCR.QgammaBase(d, j, e) + 1][1]);

    # first modify x to normalize Q
    if not ForAll(Q, j -> SLCR.IsInQ(xinv*j*x, Q)) then
        i := PositionProperty(Q, a -> not SLCR.IsOnAxis(a^(-1)*xinv, Qgamma, Q));
        if i <> fail then
            rightslp := SLCR.ProdProg(rightslp, SLCR.QProg(data, d, i, Z(q)^0));
            u := Q[i];
        elif not SLCR.IsOnAxis(xinv, Qgamma, Q) then
            u := One(bbg);
        else
            return fail;
        fi;

        # y will be in <Qgamma>, conjugating Q to Q^(x*u)
        # we apply SLCR.SLConjInQ in the dual situation
        if d > 2 then
            y := SLCR.SLConjInQ(bbg, x*u, Q, Qgamma, data.trangp[d-1],
                                data.trangpgamma[d-1], data.c[d-1], p, e, true);
        else
            y := First(data.trangpgamma[1], t -> SLCR.EqualPoints(t, x*u, Q));
        fi;
        if y = fail then
            return fail;
        fi;

        # x*u*y^(-1) normalizes Q
        vec := SLCR.SLLinearCombQ(data.trangpgamma[d-1], data.t21invtran,
                                  data.c[d-1], d, y^(-1));
        if vec = fail then
            return fail;
        fi;
        for j in [1..d-1] do
            if not IsZero(vec[j]) then
                rightslp := SLCR.ProdProg(rightslp, SLCR.QgammaProg(data, d, j, vec[j]));
            fi;
        od;
        W := x * u * y^(-1);
    else
        W := x;
    fi; # if x does not normalize Q
    # compute the matrix for the action of W on Q
    mat := [];
    for j in [1..d-1] do
        vec := SLCR.SLLinearCombQ(data.trangp[d-1], data.t21, data.c[d-1], d, Q[j]^W);
        if vec = fail then
            return fail;
        else
            Add(mat, vec);
        fi;
    od;
    det := Determinant(mat);
    if not IsOne(det) then
        gcd := Gcd(d, q-1);
        i := LogFFE(det, Z(q));
        if i mod gcd <> 0 then
            return fail;
        fi;
        exp := QuoInt(i, gcd) / QuoInt(d, gcd) mod QuoInt(q-1, gcd);
        slprog := SLCR.PowerProg(data.sprog[d], exp);
        rightslp := SLCR.ProdProg(rightslp, slprog);
        W := W * ResultOfStraightLineProgram(slprog, List(data.gens, x -> x[1]));
        smat := Z(q)^(-exp)*IdentityMat(d-1, GF(q));
        smat[1,1] := Z(q)^(-2 * exp);
        mat := mat * smat;
    fi;
    if not IsOne(Determinant(mat)) then
        return fail;
    fi;
    if d > 2 then
        #****error here
        slp := SLCR.SLSLP(data, mat^(-1), d-1);
        rightslp := SLCR.ProdProg(rightslp, slp);
        W := W * ResultOfStraightLineProgram(slp, List(data.gens, x -> x[1]));
    fi;
    # now W acts trivially on Q
    W2 := W^(-q);
    if not SLCR.IsOne(W2) then
        gcd := Gcd(q-1, d);
        i := First([1..gcd-1], n -> SLCR.IsEqual(W2, data.centre^n));
        if i = fail then
            return fail;
        fi;
        # Drop the part of the central element that is trivial in the
        # group the node stands for, so that the program is the same for
        # all elements that are equal there.
        if IsBound(data.centreOrder) then
            i := i mod data.centreOrder;
        fi;
        if i <> 0 then
            centprog := SLCR.PowerProg(data.centreprog, i);
            rightslp := SLCR.ProdProg(rightslp, centprog);
        fi;
        W := W * W2;
    fi;
    # now W is in Q
    vec := SLCR.SLLinearCombQ(data.trangp[d-1], data.t21, data.c[d-1], d, W^(-1));
    if vec = fail then
        return fail;
    fi;
    for j in [1..d-1] do
        if not IsZero(vec[j]) then
            rightslp := SLCR.ProdProg(rightslp, SLCR.QProg(data, d, j, vec[j]));
        fi;
    od;
    rightslp := SLCR.InvProg(rightslp);
    return rightslp;
end;

##############################################################################
##
#F SLCR.SL2DataStructure( <bbg> , <prime> , <power> [ , <transv.grp> , <gen> ] )
##
## We now want to group these subroutines together in order to get the
## permutation domain of $G$ acting on 1-spaces. This information alone will
## allow us to compute the matrix image of an $x$ in bbg.

SLCR.SL2DataStructure := function(arg)
    local bbg, p, e, data, data1, data2, data3, s, s1, j, j1, t, T, i, rho,
          fieldbasis, coeffmatrix, cslp;
    data := rec();
    bbg := arg[1];
    p := arg[2];
    e := arg[3];

    if Length(arg) = 3 then
        # we suppose that p^e > 3
        data1 := SLCR.SL2Search(bbg, p, e);
        if data1 = fail then
            return fail;
        fi;
        t := data1.tran;
        s1 := data1.gen;

        T := SLCR.ConstructTranGroup(bbg, t, p, e);
        if T = fail then
            return fail;
        fi;

        j1 := SLCR.Dislodge(bbg, T);
        if j1 = fail then
            return fail;
        fi;
    else
        # it is a recursive call and we already have T and j1
        T := arg[4];
        j1 := arg[5];
        if p^e > 3 then
            data1 := SLCR.SL2Search(bbg, p, e, T[2]);
            if data1 = fail then
                return fail;
            fi;
            s1 := data1.gen;
        else
            s1 := One(bbg);
        fi;
        t := T[2];
    fi;

    data2 := SLCR.Standardize(T, j1, s1);
    if data2 = fail then
        return fail;
    fi;
    j := data2.conj;
    s := data2.gen;

    data3 := SLCR.SL2ReOrder(bbg, T, s, j, p, e);
    if data3 = fail then
        return fail;
    fi;

    data.bbg := bbg;
    data.prime := p;
    data.power := e;

    rho := Z(p^e);
    data.gens := [];
    for i in [1..e] do
        data.gens[i] := [data3.trangp[i+1], [[2, 1, rho^(i-1)]]];
        data.gens[e+i] := [data3.trangpgamma[i+1], [[1, 2, rho^(i-1)]]];
    od;

    fieldbasis := Basis(GF(p^e), List([1..e], x -> rho^(x-1)));
    coeffmatrix := [];
    for i in [1..p^e-1] do
        Add(coeffmatrix, IntVecFFE(Coefficients(fieldbasis, rho^(i-1))));
    od;
    data.FB := coeffmatrix;

    data.sprog := [];
    data.sprog[2] := SLCR.SLSprog(data, 2);
    data.trangp := [];
    data.trangp[1] := data3.trangp;
    data.trangpgamma := [];
    data.trangpgamma[1] := data3.trangpgamma;

    if p = 2 then
        data.centre := One(bbg);
        data.centreprog := [];
    else
        cslp := SLCR.PowerProg(data.sprog[2], (p^e - 1)/2);
        data.centre := ResultOfStraightLineProgram(cslp, List(data.gens, x -> x[1]));
        if SLCR.IsOne(data.centre) then
            data.centreprog := [];
        else
            data.centreprog := cslp;
        fi;
    fi;

    # the following components will be used in recursion
    data.c := [];
    data.c[1] := One(bbg);
    data.cprog := [];
    data.cprog[1] := [];
    data.cprog[2] := StraightLineProgram([[1, -1, e+1, 1, 1, -1]], Length(data.gens));
    data.c[2] := (data.gens[1][1])^(-1)*data.gens[e+1][1]*(data.gens[1][1])^(-1);
    data.t21 := data.gens[1][1];
    data.t21invtran := data.t21^data.c[2];
    # in section 3.4.2, we need the inverse of the s computed here;
    # thats why it is called sinv
    data.sinv := ResultOfStraightLineProgram(data.sprog[2], List(data.gens, x -> x[1]));
    return data;
end;

###############################################################################
##
#F SLCR.SL3ConstructQ( <bbgroup> , <t> , <prime> , <power> )
##
## Now that we have a transvection, we wish to construct the group $Q$ of all
## transvections having the same centre or axis as $t$. In fact, we will be
## assuming that $Q$ is the latter. The output will consist of a record
## whose fields are
##     <tran> and <tran1> - GF(p) bases for two tran gps spanning $Q$
##           <conj>       - an elt of bbg interchanging the tran gps of $Q$
SLCR.SL3ConstructQ := function(bbg, t, pp, e)
    local out, p, tinv, u, cand, f, u1, t1new, t1, i, m, r, T1, S;
    tinv := t^(-1);
    S := [t];
    T1 := [One(bbg)];
    # from SLCR.QuickSL3DataStructure, we call with the value pp=-p, to distinguish
    # from the genuine input case. Reason: with reasonable probability,
    # QuickSL may have incorrect input, and we don't want to waste time here
    # to construct the non-existing T1. The tighter limit still has >96%
    # probability for success, if the input is correct.
    if pp < 0 then
        p := -pp;
        m := Int((p^e+1)*(p^(2*e)+p^e+1)*4*e*p/((p-1)*2*p^(2*e)));
    else
        p := pp;
        m := 8 * p^e * e;
    fi;

    i := 1;
    repeat
        r := PseudoRandom(bbg);
        u := t^r;
        cand := tinv * (u^(-1)) * t * u;
        if not SLCR.IsOne(cand) and ForAll(S, s -> SLCR.CommutesWith(s, cand)) then
            if Length(S) = 1 then
                f := r;
                u1 := u;
                t1 := (u1^(-1)) * tinv * u1 * t;
                SLCR.AppendTran(T1, t1, p);
                Add(S, t1);
            else
                t1new := Comm(u1, cand);
                if SLCR.Position(T1, t1new) = fail then
                    SLCR.AppendTran(T1, t1new, p);
                fi;
            fi;
        fi;
        i := i+1;
    until Length(T1) = p^e or i = m;
    if Length(T1) < p^e then
        return fail;
    fi;
    out := rec(tran := t, trangp1 := T1, conj := f);
    return out;
end;

# So we now have a listing of T1, bases B and B1 for the tran groups T and T1,
# and the element f = conj.
#
#       $Q$                  <-------->              < B , B1 >
#   $Q(alpha)$               <-------->         < B , B1^(f^(-1)) >
# $Q(beta)$ = $Q(alpha)^f$   <-------->            < B^f , B1 >
#      $L$                   <-------->        < B^f , B1^(f^(-1)) >
#
# We now want to regard $L$ as a black box group in its own right, and make
# a recursive call to dimension 2. Note we don't need to compute everything
# in the data structure here, since we already have $t1$ so we don't need to
# compute a transvection. We don't have $s$, and we don't have $j$, but we do
# have the effect of conjugation by $j$, since we have B^f. Also, we have
# a complete listing of $T1^(f^(-1))$, which will be the eventual primary
# transvection group, so we don't need SLCR.ConstructTranGroup. So we need to use
# a shortcut SLCR.SL2Search to find $s$, we need SLCR.Standardize and we need the
# full SL2Reorder.
# The truncated call to SLCR.SL2DataStructure will take as input the (listed)
# principal transvection group (which will be T1^(f^(-1)), together with a
# tran of L not in T1^(f^(-1)) (this will be t^f)

#############################################################################
##
#F SLCR.LDataStructure( <bbg> , <prime> , <power> , <trangp> , <t> )
##
## Here L = < T1^(f^(-1)) , t^f > is an SL(2,q).
## The output will be a reordered T, together with bases (with their matrix
## images) of T and T^j. We will also have straightline line programs to $s$
## normalizing T and T^j of order q-1 and to $j$.
## <trangp> will actually be T1^(f^(-1)), and <t> will be t^f.

SLCR.LDataStructure := function(bbg, p, e, T, x)
    local gens, lbbg;
    gens := Concatenation(List([1..e], y -> T[p^(y-1)+1]), [x]);
    lbbg := SubgroupNC(bbg, gens);
    return SLCR.SL2DataStructure(lbbg, p, e, T, x);
end;

##########################################################################
##
#F SLCR.ComputeGamma( <f>, <Q>, <trangp> )
##
## Note. This construction will only be used in dimension 3.
## Q, Qalpha are given by GF(q)-generators, trangp is listed,
## f is in the paper, section 3.6.3
## We construct an element <test> which conjugates alpha to gamma.
## At this stage, we do not need a transvection to do the job.

SLCR.ComputeGamma := function(f, Q, T)
    local U, t, finv;
    U := List(Q, x -> x^f);
    t := T[2];
    finv := f^(-1);
    return SLCR.FirstImage(T, x -> finv * x,
        test -> ForAll(U{[1, 2]}, u -> SLCR.CommutesWith(Comm(u, t^test), u)));
end;

############################################################################
##
#F SLCR.SLConstructBasisQ( <data>, <Q>, <Qgamma>, <dim>, <field size> )
##
## <data> is the data structure of L to construct straight-line programs

SLCR.SLConstructBasisQ := function(data, Q, Qgamma, d, q)
    local t21, t21invtran, c, baseQ, baseQgamma, i, s, sinv, T, Tgamma, b1, b1prime;
    t21 := data.t21;
    t21invtran := data.t21invtran;
    sinv := data.sinv;
    s := sinv^(-1);
    c := data.c[d-1];
    # find a nontrivial element of the first transvection group of Q
    b1 := SLCR.FirstImage(Q, x -> Comm(x, t21), b -> not SLCR.IsOne(b));
    if b1 = fail then
        return fail;
    fi;

    # find a nontrivial element of the first transvection group of Qgamma
    b1prime := SLCR.FirstImage(Qgamma, x -> Comm(x, t21invtran), b -> not SLCR.IsOne(b));
    if b1prime = fail then
        return fail;
    fi;

    # list the transvection groups and bases
    T := [One(b1), b1];
    for i in [3..q] do
        T[i] := sinv * T[i-1] * s;
    od;

    baseQ := [b1];
    for i in [2..d-1] do
        baseQ[i] := baseQ[i-1]^c;
    od;

    Tgamma := [One(b1prime), b1prime];
    for i in [3..q] do
        Tgamma[i] := s * Tgamma[i-1] * sinv;
    od;

    baseQgamma := [b1prime];
    for i in [2..d-1] do
        baseQgamma[i] := baseQgamma[i-1]^c;
    od;

    return rec(trangpQ := T,
               baseQ := baseQ,
               baseQgamma := baseQgamma,
               trangpQgamma := Tgamma,
               conj := c,
               lincombQ := t21,
               lincombQgamma := t21invtran);
end;

##########################################################################
##
#F SLCR.SLLabelPoint( <bbg> , <h> , <basisrecord> , <prime> , <power> , <dim> )
##
## Given a group element <h> we wish to label the <point> corresponding to
## the group <Qgamma>^<h>, given the required info.
## <basisrecord> is the output of SLCR.SLConstructBasisQ

SLCR.SLLabelPoint := function(bbg, h, data, p, e, d)
    local vec, Q, Qgamma, T, Tgamma, t21, c, i, w, rho, a;
    rho := PrimitiveRoot(GF(p^e));
    Q := data.baseQ;
    Qgamma := data.baseQgamma;
    T := data.trangpQ;
    Tgamma := data.trangpQgamma;
    c := data.conj;
    t21 := data.lincombQ;

    if SLCR.EqualPoints(One(bbg), h, Qgamma) then
        vec := [];
        for i in [1..d-1] do
            vec[i] := 0*rho;
        od;
        vec[d] := rho^0;

    elif not SLCR.IsOnAxis(h, Qgamma, Q) then
        w := SLCR.SLConjInQ(bbg, h, Qgamma, Q, Tgamma, T, c, p, e, true);
        if w = fail then
            return fail;
        fi;
        vec := SLCR.SLLinearCombQ(T, t21, c, d, w);
        if vec = fail then
            return fail;
        fi;
        vec[d] := rho^0;

    else # label an element of Q
        for i in [1..d-1] do
            a := Qgamma[i]^h;
            w := SLCR.FirstImage(Q{[1, 2]}, b -> Comm(a, b), x -> not SLCR.IsOne(x));
            if w <> fail then
                break;
            fi;
        od;
        if w = fail then
            return fail;
        fi;
        vec := SLCR.SLLinearCombQ(T, t21, c, d, w);
        if vec = fail then
            return fail;
        fi;
        vec[d] := 0*rho;
    fi;
    return vec;
end;

##########################################################################
##
#F SLCR.SLConstructGammaTransv( <bbgrp>, <transv grp>, <point> )
##
## Given the transvection group T and a basis for Q(gamma)
## find a transvection conjugating T into Q(gamma)

SLCR.SLConstructGammaTransv := function(bbg, T, Qgamma)
    # T^Qgamma[1] has an element conjugating alpha to gamma
    return SLCR.FirstImage(T{[2..Length(T)]}, t -> t^Qgamma[1],
                           j -> SLCR.EqualPoints(T[2]^j, One(bbg), Qgamma));
end;

###########################################################################
##
#F SLCR.SLExchangeL( <data>, <GF(q) basis>, <GF(q) basis>, <GF(p) basis> )
##
## After recursion, we have to choose between Llambda and its inverse
## transpose. In fact, we shall exchange Q and Qgamma

SLCR.SLExchangeL := function(data, Q, Qgamma, pQ)
    local i, j, p, e, q, bbg, t21, trangp, t31, comm, temp;
    bbg := data.bbg;
    t21 := data.t21;
    p := data.prime;
    e := data.power;
    q := p^e;

    # Comm(Q[i], t21) is a nontrivial element of the first transvection group
    # of Q
    i := PositionProperty(Q, x -> not SLCR.IsOne(Comm(x, t21)));
    if i = fail then
        return fail;
    fi;

    # construct that transvection group
    j := 1;
    trangp := [One(bbg)];
    repeat
        comm := Comm(pQ[(i-1)*e+j], t21);
        if SLCR.Position(trangp, comm) = fail then
            SLCR.AppendTran(trangp, comm, p);
        fi;
        j := j+1;
    until Length(trangp) = q or j > e;
    if Length(trangp) < q then
        return fail;
    fi;

    t31 := data.gens[2*e+1][1];
    if not ForAll(Q, x -> SLCR.Position(trangp, Comm(x, t31)) <> fail) then
        temp := Q;
        Q := Qgamma;
        Qgamma := temp;
    fi;
    return [Q, Qgamma];
end;

#########################################################################
##
#F SLCR.AttachSLNewgens( <SLdatastr>, <basisrecord>, <dim>, <jgamma> )
##
## Attaches (bboxgenerator,matrix) pairs to the list obtained from
## recursion. No output, only the side effect on the input generator list.
## <SLdatastr> is the record of SL, <basisrecord> is the output of
## SLCR.SLConstructBasisQ

SLCR.AttachSLNewgens := function(data, data3, d, jgamma)
    local e, rho, i, j, conj, vec, a, newTgamma;

    # We wish to keep the same format as SLCR.SL2DataStructure. We attach
    # GF(p)-generators for Q, then for Qgamma.
    # From the matrices, we store only the unique nondiagonal, nonzero entry
    # and its position.
    # <data> is the main data structure; <data3> is the output of
    # SLCR.SLConstructBasisQ .

    e := data.power;
    rho := Z(data.prime^e);
    conj := One(data.bbg);
    vec := SLCR.SLLabelPoint(data.bbg, jgamma^(-1)*data3.trangpQgamma[2],
                             data3, data.prime, e, d);
    if vec = fail or IsZero(vec[1]) then
        return;
    fi;
    a := LogFFE(vec[1], rho);
    if a > 0 then
        newTgamma := [One(data.bbg)];
        Append(newTgamma, data3.trangpQgamma{[a+2..data.prime^e]});
        Append(newTgamma, data3.trangpQgamma{[2..a+1]});
        data3.trangpQgamma := newTgamma;
    fi;

    for j in [1..d-1] do
        for i in [1..e] do
            data.gens[SLCR.QBase(d, j, e) + i] :=
                [data3.trangpQ[i+1]^conj, [[d, j, rho^(i-1)]]];
            data.gens[SLCR.QgammaBase(d, j, e) + i] :=
                [data3.trangpQgamma[i+1]^conj, [[j, d, rho^(i-1)]]];
        od;
        conj := conj*data.c[d-1];
    od;
end;

###########################################################################
##
#F SLCR.SLFinishConstruction( <bbgroup>, <data>, <basisrecord>, <dim> )
##
## last steps of the SL data structure construction
## <data> is the data structure already constructed,
## <basisrecord> is the output of SLCR.SLConstructBasisQ

SLCR.SLFinishConstruction := function(bbg, data2, data3, d)
    local p, e, q, jgamma, cprog, ccprog, mat, i, gcd, centgen, centslp;
    p := data2.prime;
    e := data2.power;
    q := p^e;

    # we construct a transvection for jgamma
    jgamma := SLCR.SLConstructGammaTransv(bbg, data3.trangpQ, data3.baseQgamma);
    if jgamma = fail then
        return fail;
    fi;

    SLCR.AttachSLNewgens(data2, data3, d, jgamma);
    if Length(data2.gens) < d * (d-1) * e then
        Info(InfoRecog, 2, "SLCR: failed in Attach in dim=", d);
        return fail;
    fi;

    data2.bbg := bbg;
    data2.sprog[d] := SLCR.SLSprog(data2, d);
    for i in [1..d-1] do
        if IsBound(data2.sprog[i]) and IsStraightLineProgram(data2.sprog[i]) then
            data2.sprog[i] := StraightLineProgram(LinesOfStraightLineProgram(data2.sprog[i]),
                                                  NrInputsOfStraightLineProgram(data2.sprog[d]));
        fi;
    od;
    mat := IdentityMat(d, GF(q));
    mat[1,1] := 0 * Z(q);
    mat[d,d] := 0 * Z(q);
    mat[1,d] := (-1)^d*Z(q)^0;
    mat[d,1] := (-1)^(d-1)*Z(q)^0;
    cprog := SLCR.SLSLP(data2, mat, d);
    ccprog := StraightLineProgram(LinesOfStraightLineProgram(data2.cprog[d-1]),
                                  NrInputsOfStraightLineProgram(cprog));
    data2.cprog[d] := SLCR.ProdProg(ccprog, cprog);
    for i in [1..d-1] do
        if IsBound(data2.cprog[i]) and IsStraightLineProgram(data2.cprog[i]) then
            data2.cprog[i] := StraightLineProgram(LinesOfStraightLineProgram(data2.cprog[i]),
                                                  NrInputsOfStraightLineProgram(data2.cprog[d]));
        fi;
    od;
    data2.c[d] := data2.c[d-1] * ResultOfStraightLineProgram(cprog, List(data2.gens, x -> x[1]));
    data2.trangp[d-1] := data3.trangpQ;
    data2.trangpgamma[d-1] := data3.trangpQgamma;

    gcd := Gcd(q-1, d);
    if gcd = 1 then
        data2.centre := One(bbg);
        data2.centreprog := [];
    else
        centgen := Z(q)^((q-1)/gcd) * IdentityMat(d, GF(q));
        centslp := SLCR.SLSLP(data2, centgen, d);
        data2.centre := ResultOfStraightLineProgram(centslp, List(data2.gens, x -> x[1]));
        if SLCR.IsOne(data2.centre) then
            data2.centreprog := [];
        else
            data2.centreprog := centslp;
        fi;
    fi;
    return data2;
end;

##########################################################################
##
#F SLCR.SL3DataStructure( <bbgroup> , <prime> , <power> )
##
## gather together all of the necessary information.

SLCR.SL3DataStructure := function(bbg, p, e)
    local r, t, data1, T1, t1, t1inv, f, finv, T1finv, T, jgamma, Qgamma,
          data2, data3;
    r := SLCR.FindGoodElement(bbg, p, e, 3, 14*p^e);
    if r = fail then
        Info(InfoRecog, 3, "SLCR.FindGoodElement could not find r");
        return fail;
    fi;
    t := r^(p^e - 1);
    data1 := SLCR.SL3ConstructQ(bbg, t, p, e);
    if data1 = fail then
        return fail;
    fi;
    T1 := data1.trangp1;
    # T1 was listed by SLCR.AppendTran => generators in positions p^i + 1
    t1 := T1[2];
    t1inv := t1^(-1);
    f := data1.conj;
    finv := f^(-1);
    T1finv := List(T1, x -> f*x*finv);
    T := List(T1finv, x -> x^(-1) * t1inv * x * t1);
    jgamma := SLCR.ComputeGamma(f, [t, t1], T);
    if jgamma = fail then
        return fail;
    fi;

    data2 := SLCR.LDataStructure(bbg, p, e, T1finv, t^f);
    if data2 = fail then
        return fail;
    fi;
    Qgamma := [t^jgamma];
    Add(Qgamma, Qgamma[1]^data2.c[2]);
    data3 := SLCR.SLConstructBasisQ(data2, [t, t1], Qgamma, 3, p^e);
    if data3 = fail then
        return fail;
    fi;
    data2 := SLCR.SLFinishConstruction(bbg, data2, data3, 3);
    return data2;
end;

##########################################################################
##
#F SLCR.QuickSL3DataStructure( <bbgroup> , <prime> , <power> )
##
## info needed in section 3.2.2

SLCR.QuickSL3DataStructure := function(bbg, p, e)
    local t, data1, T1, t1, t1inv, f, finv, T1finv, T, jgamma, B, B1, B1finv;
    t := GeneratorsOfGroup(bbg)[1];
    data1 := SLCR.SL3ConstructQ(bbg, t, -p, e);
    # We call SLCR.SL3ConstructQ with a negative value so that routine knows
    # that the call is from here and not from SLCR.SL3DataStructure.
    if data1 = fail then
        return fail;
    fi;
    T1 := data1.trangp1;
    # T1 was listed by SLCR.AppendTran => generators in positions p^i + 1
    t1 := T1[2];
    t1inv := t1^(-1);
    f := data1.conj;
    finv := f^(-1);
    T1finv := List(T1, x -> f*x*finv);
    T := List(T1finv, x -> x^(-1) * t1inv * x * t1);
    jgamma := SLCR.ComputeGamma(f, [t, t1], T);
    if jgamma = fail then
        return fail;
    fi;
    B := List([1..e], x -> T[p^(x-1) + 1]);
    B1 := List([1..e], x -> T1[p^(x-1) + 1]);
    B1finv := List([1..e], x -> T1finv[p^(x-1) + 1]);
    return rec(T := T,
               T1 := T1,
               B := B,
               B1 := B1,
               B1finv := B1finv,
               jgamma := jgamma,
               Lgen := B[1]^f);
end;

###########################################################################
## SLCR.SLFindGenerators(<bbg>,<J data str.>,<random elmt>,<prime>,<power>,<dim>)
##
## given J as in sec. 3.2.2, we create generators for L, Q, Qgamma

SLCR.SLFindGenerators := function(bbg, data1, r, p, e, d)
    local i, j, q, limit, tau, tauinv, jgamma, jgammainv, qalpha, Q, pQ, Lgen,
          Qgamma, pQalpha, Tgamma, u;
    q := p^e;
    tau := r^p;
    tauinv := tau^(-1);
    jgamma := data1.jgamma;
    jgammainv := jgamma^(-1);
    Q := [data1.B[1], data1.B1[1]];
    Qgamma := [jgammainv*data1.B[1]*jgamma, jgammainv*data1.B1finv[1]*jgamma];
    qalpha := data1.B1finv[1];
    pQ := Concatenation(data1.B, data1.B1);
    pQalpha := Concatenation(data1.B, data1.B1finv);
    Lgen := [data1.Lgen];
    if d mod 2 = 0 then
        limit := d-2;
    else
        if q = 2 then
            limit := d+1;
        else
            limit := d-1;
        fi;
    fi;
    for i in [2..limit] do
        Q[i+1] := tauinv*Q[i]*tau;
        qalpha := tauinv * qalpha * tau;
        Qgamma[i+1] := jgammainv * qalpha * jgamma;
        Lgen[i] := Lgen[i-1]^tau;
        for j in [1..e] do
            Add(pQ, tauinv*pQ[(i-1)*e+j]*tau);
            Add(pQalpha, pQalpha[(i-1)*e+j]^tau);
        od;
    od;
    # H as in 3.3.1 is generated by pQ and Lgen and pQalpha
    # LQ/Q is generated by Lgen and all but first e elements of pQalpha
    Tgamma := [One(bbg)];
    for i in [1..e] do
        SLCR.AppendTran(Tgamma, jgammainv * pQalpha[i] * jgamma, p);
    od;

    for i in [e+1 .. Length(pQalpha)] do
        u := First(data1.T, t -> SLCR.EqualPoints(pQalpha[i], t, Qgamma));
        if u = fail then
            Info(InfoRecog, 3, "failed modifying L");
            return fail;
        fi;
        pQalpha[i] := pQalpha[i] * u^(-1);
    od;

    for i in [1..Length(Lgen)] do
        u := SLCR.SLConjInQ(bbg, Lgen[i], Qgamma, Q, Tgamma, data1.T, pQ, p, e, false);
        if u = fail then
            Info(InfoRecog, 3, "failed modifying L,2");
            return fail;
        else
            Lgen[i] := Lgen[i] * u^(-1);
        fi;
    od;

    # we conjugate the L-generators in pQalpha so that PseudoRandom
    # does not get an input overwhelmingly in a small subgroup
    for i in [1..limit] do
        for j in [1..e] do
            Add(Lgen, pQalpha[i*e+j]^Lgen[i]);
        od;
    od;
    return rec(Lgen := Lgen,
               Q := Q,
               Qgamma := Qgamma,
               pQ := pQ);
end;

#########################################################################
##
#F SLCR.SLDataStructure( <bbg>, <prime>, <power>, <dim> )
##
## Main function to compute constructive isomorphism

SLCR.SLDataStructure := function(bbg, p, e, d)
    local i, j, stop, q, r, t, u1, u2, sl3, data1, Q, pQ, Lgen,
          Qgamma, genrec, L, data2, vectors, data3;
    if d = 2 then
        return SLCR.SL2DataStructure(bbg, p, e);
    fi;

    if d = 3 then
        return SLCR.SL3DataStructure(bbg, p, e);
    fi;

    # start general case
    q := p^e;

    if d = 4 and q in [2, 3, 5, 9, 17] then
        # We cannot guarantee that the p-part of the random r is a transvection.
        # The probability for that is at least 2/3, so going back to
        # SLCR.FindGoodElement 8 times ensures success w/ prob > 1-1/2^8, since with
        # good input, we have success with prob well above 3/4.
        # We work with a tighter limit on the number of triples tried, so
        # we do not waste too much time in case of a bad $r$.
        j := 1;
        stop := false;
        repeat
            r := SLCR.SL4FindGoodElement(bbg, p, e, 30*q);
            if r = fail then
                j := j+1;
            else
                i := 1;
                t := r^(p^(e*(d-2)) - 1);
                repeat
                    u1 := t^PseudoRandom(bbg);
                    if not SLCR.IsOne(Comm(t, u1)^p) then
                        u2 := t^PseudoRandom(bbg);
                        sl3 := SubgroupNC(bbg, [t, u1, u2]);
                        data1 := SLCR.QuickSL3DataStructure(sl3, p, e);
                        if data1 <> fail then
                            Info(InfoRecog, 3, "constructed L with j=", j, "   i=", i,
                                 "  limit=", Int(2*(1 - 1/q)^(-5)));
                            stop := true;
                        fi;
                    else
                        i := i+1;
                    fi;
                until stop or i > 2 * (1 - 1/q)^(-5);
                if not stop then
                    j := j+1;
                else
                    genrec := SLCR.SLFindGenerators(bbg, data1, r, p, e, d);
                    if genrec = fail then
                        stop := false;
                        j := j+1;
                    fi;
                fi;
            fi; # r = fail
        until stop or j = 9;
        if not stop then
            Info(InfoRecog, 3, "could not construct L");
            return fail;
        fi;
    else # d>4 or q is not one of the bad values
        # now r is guaranteed to be a transvection, if bbg is really SL(d,q)
        if d > 4 then
            r := SLCR.FindGoodElement(bbg, p, e, d, 4 * q * (d-2) * Log(d, 2));
        else
            r := SLCR.SL4FindGoodElement(bbg, p, e, 16 * q);
        fi;
        if r = fail then
            Info(InfoRecog, 3, "SLCR.FindGoodElement could not find r");
            return fail;
        fi;
        t := r^(p^(e*(d-2)) - 1);
        stop := false;
        i := 1;
        repeat
            u1 := t^PseudoRandom(bbg);
            if not SLCR.IsOne(Comm(t, u1)^p) then
                u2 := t^PseudoRandom(bbg);
                sl3 := SubgroupNC(bbg, [t, u1, u2]);
                data1 := SLCR.QuickSL3DataStructure(sl3, p, e);
                if data1 <> fail then
                    Info(InfoRecog, 3, "constructed L with i=", i, "  limit=",
                         Int((1 - 1/q)^(-5) * Log(8*d^2, 2)));
                    stop := true;
                fi;
            else
                i := i+1;
            fi;
        until stop or i > (1 - 1/q)^(-5) * Log(8*d^2, 2);
        if not stop then
            Info(InfoRecog, 3, "could not construct L");
            return fail;
        fi;
        genrec := SLCR.SLFindGenerators(bbg, data1, r, p, e, d);
        if genrec = fail then
            return fail;
        fi;

    fi; # d=4 and q in [2,3,5,9,17]

    Lgen := genrec.Lgen;
    Q := genrec.Q;
    Qgamma := genrec.Qgamma;
    pQ := genrec.pQ;

    L := SubgroupNC(bbg, Lgen);

    data2 := SLCR.SLDataStructure(L, p, e, d-1);
    if data2 = fail then
        return fail;
    fi;

    vectors := SLCR.SLExchangeL(data2, Q, Qgamma, pQ);
    if vectors = fail then
        return fail;
    fi;
    data3 := SLCR.SLConstructBasisQ(data2, vectors[1], vectors[2], d, q);
    if data3 = fail then
        return fail;
    fi;
    data2 := SLCR.SLFinishConstruction(bbg, data2, data3, d);
    return data2;
end;

# Replace the elements with memory in data by plain ones
SLCR.StripData := function(data)
    local i, j;
    for i in [1..Length(data.gens)] do
        data.gens[i][1] := StripMemory(data.gens[i][1]);
    od;
    for i in [1..Length(data.trangp)] do
        for j in [1..Length(data.trangp[i])] do
            data.trangp[i][j] := StripMemory(data.trangp[i][j]);
            data.trangpgamma[i][j] := StripMemory(data.trangpgamma[i][j]);
        od;
    od;
    data.centre := StripMemory(data.centre);
    data.c := StripMemory(data.c);
    data.t21 := StripMemory(data.t21);
    data.t21invtran := StripMemory(data.t21invtran);
    data.sinv := StripMemory(data.sinv);
end;

# Whether data rewrites three random elements of the simple socle of the
# node, that is, whether data is a constructive isomorphism for the socle
SLCR.RewritesSocle := function(ri, data, d)
    local genlist, s, slp;
    genlist := List(data.gens, x -> StripMemory(x[1]));
    for s in List([1 .. 3], j -> PseudoRandom(ri!.simplesocle)) do
        slp := SLCR.SLSLPbb(data, s, d);
        if slp = fail or
           not isequal(ri)(s, ResultOfStraightLineProgram(slp, genlist)) then
            return false;
        fi;
    od;
    return true;
end;

# Here comes the code linking all this to the recog package:
#! @BeginChunk SLCR.FindHom
#! Given two integers d and q and a group G which must be isomorphic to SL(d,q),
#! this function recognises G constructively and stores the result in ri.
#!
#! TODO: find a better name.
#! @EndChunk
SLCR.FindHom := function(ri, G, d, q)
    local GM, data, data2, e, genlist, gens, i, leafdata, p, slp, y;
    p := FactorsInt(q);
    e := Length(p);
    p := p[1];
    GM := GroupWithMemory(G);
    gens := GeneratorsOfGroup(G);
    if IsEmpty(gens) then
        gens := [One(G)];
    fi;
    for i in [1 .. 10] do
        Info(InfoRecog, 2, "Trying constructive recognition...");
        data := SLCR.CallWithTests(isone(ri), isequal(ri),
                                   SLCR.SLDataStructure, [GM, p, e, d]);
        if data = fail then
            continue;
        fi;
        genlist := List(data.gens, x -> x[1]);
        # the projective order in a projective node
        data.centreOrder := OrderFunc(ri)(StripMemory(data.centre));
        data.isone := isone(ri);
        data.isequal := isequal(ri);
        data2 := data;
        for y in gens do
            slp := SLCR.SLSLPbb(data, y, d);
            if slp = fail or
               not isequal(ri)(StripMemory(y),
                               ResultOfStraightLineProgram(slp, genlist)) then
                data := fail;
                break;
            fi;
        od;
        if data <> fail then
            break;
        fi;
        Info(InfoRecog, 2,
             "Constructive recognition did not cover all generators.");
        # If the data is right for the socle, a generator lies outside it,
        # and further tries cannot help. SLCR.FindHomOuter takes the data
        # from here.
        if IsBound(ri!.simplesocle) and SLCR.RewritesSocle(ri, data2, d) then
            Info(InfoRecog, 2, "G is larger than its socle PSL(", d, ",", q, ").");
            SLCR.StripData(data2);
            ri!.slcrSocleData := rec(data := data2, d := d, q := q);
            return TemporaryFailure;
        fi;
    od;
    if data = fail then
        return TemporaryFailure;
    fi;
    Info(InfoRecog, 2, "Constructive recognition: success!");
    genlist := List(data.gens, x -> x[1]);
    SLCR.StripData(data);

    ri!.data := data;
    ri!.dimension := d;
    Setslpforelement(ri, SLPforElementFuncsMatrix.SLConstructive);
    SetFilterObj(ri, IsLeaf);
    SetNiceGens(ri, StripMemory(genlist));
    Setslptonice(ri, SLPOfElms(genlist));

    # G is a quotient of SL(d,q) by a central subgroup, and data.centre is the
    # image of a generator of the centre of SL(d,q).
    SetSize(ri, Product([0..d-1], i -> q^d-q^i) / ((q-1)*Gcd(d, q-1))
                * data.centreOrder);
    # d and q come from a Monte Carlo naming algorithm
    leafdata := RECOG.LeafDataSLQuotient(d, q, data.centreOrder, "SLCR");
    leafdata.proven := false;
    SetLeafData(ri, leafdata);
    return Success;
end;

SLPforElementFuncsMatrix.SLConstructive := function(ri, x)
    return SLCR.SLSLPbb(ri!.data, x, ri!.dimension);
end;

#############################################################################
##
## Groups with socle PSL(d,q) and outer automorphisms
##
## Let S = PSL(d,q), q = p^e, be the socle of G. Then x in G induces on the
## natural module of S a map m -> h_x^-1 tau_x(m) h_x, with h_x in GL(d,q)
## unique up to scalars and tau_x = phi^k gamma^eps, where phi raises the
## entries to the p-th power and gamma is the inverse transpose, which is
## inner for d = 2. Let a_x be the discrete logarithm of det(h_x) modulo
## g = gcd(d, q-1). Then h_xy = tau_y(h_x) h_y, so x -> (a_x, k, eps) is a
## homomorphism onto a subgroup of Out(S) = Z_g : (Z_e x Z_c), c = 2 for
## d > 2 and c = 1 for d = 2, in which phi acts on Z_g as multiplication
## by p and gamma as -1. Its kernel is S, projectively. SLCR.FindHom covers
## only S, so G splits into this homomorphism and S.
##
## The image is a permutation group: (a, k, eps) maps the point (b, j, eta)
## of Z_g x Z_e x Z_c to (tau(b) + a, j + k, eta + eps).

# The natural matrix of data.gens[i]
SLCR.NaturalMat := function(data, d, i)
    local m, t;
    m := IdentityMat(d, GF(data.prime^data.power));
    for t in data.gens[i][2] do
        m[t[1], t[2]] := m[t[1], t[2]] + t[3];
    od;
    return m;
end;

# The element (a, k, eps) of Out(S) as a permutation
SLCR.OuterPerm := function(r, a, k, eps)
    local index, s;
    # the position of [b, j, eta] in r.points
    index := {b, j, eta} -> 1 + eta + r.c * (j + r.e * b);
    s := (-1)^eps * r.p^k;
    return PermList(List(r.points, pt -> index((s * pt[1] + a) mod r.g,
                                               (pt[2] + k) mod r.e,
                                               (pt[3] + eps) mod r.c)));
end;

# The image of x in Out(S), or fail if x does not normalise S
SLCR.HomOuter := function(r, x)
    local data, p, e, imgs, i, slp, m, z, M, t, iso;
    data := r.data;
    p := data.prime;
    e := data.power;
    imgs := [];
    for i in r.roots do
        slp := SLCR.SLSLPbb(data, data.gens[i][1]^x, r.d);
        if slp = fail then
            return fail;
        fi;
        m := ResultOfStraightLineProgram(slp, r.natgens);
        # m is a transvection times a central scalar z; m^p = z^p
        z := (m^p)[1,1]^(p^(e-1));
        Add(imgs, m / z);
    od;
    M := GModuleByMats(imgs, GF(p^e));
    for t in r.twists do
        iso := MTX.IsomorphismModules(t.module, M);
        if iso <> fail then
            return SLCR.OuterPerm(r,
                LogFFE(DeterminantMat(iso), Z(p^e)) mod r.g, t.k, t.eps);
        fi;
    od;
    return fail;
end;

SLCR.FindHomOuter := function(ri, G, d, q)
    local p, e, data, i, r, roots, imgs, H, tau, k, eps;
    p := FactorsInt(q);
    e := Length(p);
    p := p[1];
    r := rec(d := d, p := p, e := e, g := Gcd(d, q-1));
    if d = 2 then
        r.c := 1;
    else
        r.c := 2;
    fi;
    if r.g * r.e * r.c = 1 then
        return TemporaryFailure;
    fi;

    # The black-box data for S. The data from SLCR.FindHom was built on G;
    # its p-elements lie in S if p does not divide |G:S|, which divides
    # g*e*c, and p does not divide g.
    if IsBound(ri!.slcrSocleData) and ri!.slcrSocleData.d = d
       and ri!.slcrSocleData.q = q and (e * r.c) mod p <> 0 then
        data := ri!.slcrSocleData.data;
    else
        for i in [1 .. 10] do
            data := SLCR.CallWithTests(isone(ri), isequal(ri),
                SLCR.SLDataStructure,
                [Group(List(GeneratorsOfGroup(ri!.simplesocle), StripMemory)),
                 p, e, d]);
            if data = fail then
                continue;
            fi;
            data.centreOrder := OrderFunc(ri)(data.centre);
            data.isone := isone(ri);
            data.isequal := isequal(ri);
            if SLCR.RewritesSocle(ri, data, d) then
                break;
            fi;
            data := fail;
        od;
        if data = fail then
            return TemporaryFailure;
        fi;
        SLCR.StripData(data);
    fi;

    # The transvections at (d,j) and (j,d) with entries 1, rho, ...,
    # rho^(e-1) generate SL(d,q). Entry 1 alone would give SL(d,p), which a
    # field automorphism fixes.
    r.data := data;
    r.natgens := List([1 .. Length(data.gens)], i -> SLCR.NaturalMat(data, d, i));
    r.roots := Concatenation(List([1 .. d-1], j -> Concatenation(
                   SLCR.QBase(d, j, e) + [1 .. e],
                   SLCR.QgammaBase(d, j, e) + [1 .. e])));
    roots := r.natgens{r.roots};
    # the natural module twisted by phi^k gamma^eps
    r.twists := [];
    for eps in [0 .. r.c - 1] do
        for k in [0 .. e - 1] do
            tau := m -> List(m, row -> List(row, a -> a^(p^k)));
            if eps = 1 then
                tau := m -> TransposedMat(List(m^-1, row -> List(row, a -> a^(p^k))));
            fi;
            Add(r.twists, rec(k := k, eps := eps,
                              module := GModuleByMats(List(roots, tau), GF(q))));
        od;
    od;
    r.points := Cartesian([0 .. r.g - 1], [0 .. e - 1], [0 .. r.c - 1]);

    imgs := List(GeneratorsOfGroup(G), x -> SLCR.HomOuter(r, x));
    if fail in imgs or ForAll(imgs, IsOne) then
        return TemporaryFailure;
    fi;
    Info(InfoRecog, 2, "Found outer automorphisms of order ",
         Order(Group(imgs)), " over PSL(", d, ",", q, ").");

    # generators inducing inner automorphisms lie in the kernel
    Append(gensN(ri), ri!.gensHmem{Positions(List(imgs, IsOne), true)});
    H := GroupWithGenerators(imgs);
    SetHomom(ri, GroupHomByFuncWithData(G, H, SLCR.HomOuter, r));
    Setmethodsforimage(ri, FindHomDbPerm);
    return Success;
end;

# A stabiliser chain whose orbits have at most this length is cheaper than
# SLCR.FindHomOuter: recognising L2(4096).2 in GO-(4,64) takes 4 s with the
# chain and 40 s with the split. For L2(1331).3 in GL(8,11) the limit
# mostly stops the chain within 1 s; without it, the chain takes 50 s.
SLCR.OuterOrbitLimit := 10000;

# Recognise G, whose socle is PSL(d,q), by a stabiliser chain if its orbits
# are short, else by SLCR.FindHomOuter
SLCR.RecogniseOuter := function(ri, G, d, q)
    if RECOG.StabilizerChainProj(ri, SLCR.OuterOrbitLimit) = Success then
        return Success;
    fi;
    return SLCR.FindHomOuter(ri, G, d, q);
end;
