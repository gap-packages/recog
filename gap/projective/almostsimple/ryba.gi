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
##  Constructive membership in a sporadic group given by standard generators,
##  by the reduction to involution centralisers of P. E. Holmes,
##  S. A. Linton, E. A. O'Brien, A. J. E. Ryba and R. A. Wilson,
##  Constructive membership in black-box groups, J. Group Theory 11 (2008),
##  747-763. The centralisers are recognised by recog.
##
##  Everything is modulo scalars: orders are projective orders, and an SLP
##  is correct if it evaluates to the element times a scalar.
##
#############################################################################

# The orders of the involution centralisers of the sporadic simple groups,
# one entry per class of involutions, from the CTblLib tables.
RECOG.RybaCentraliserOrders := rec(
    M11 := [ 48 ],
    M12 := [ 240, 192 ],
    J1 := [ 120 ],
    M22 := [ 384 ],
    J2 := [ 1920, 240 ],
    M23 := [ 2688 ],
    HS := [ 7680, 2880 ],
    J3 := [ 1920 ],
    M24 := [ 21504, 7680 ],
    McL := [ 40320 ],
    He := [ 161280, 21504 ],
    Ru := [ 245760, 116480 ],
    Suz := [ 3317760, 161280 ],
    ON := [ 161280 ],
    Co3 := [ 2903040, 190080 ],
    Co2 := [ 743178240, 41287680, 1474560 ],
    Fi22 := [ 18393661440, 53084160, 1769472 ],
    HN := [ 177408000, 3686400 ],
    Ly := [ 39916800 ],
    Th := [ 92897280 ],
    Fi23 := [ 129123503308800, 73574645760, 318504960 ],
    Co1 := [ 89181388800, 2012774400, 389283840 ],
    J4 := [ 21799895040, 1816657920 ],
    ("Fi24'") := [ 258247006617600, 160526499840 ] );

# The names for which NameSporadic tries RECOG.RybaLeaf before the hints.
RECOG.RybaNames := [ "J4", "ON", "Th", "HN", "Ly", "Fi23", "Fi24'" ];

# StripMemory of a matrix without memory returns an uncompressed copy,
# which makes arithmetic over GF(3) about 30 times slower.
RECOG.RybaStrip := function(x)
    if IsObjWithMemory(x) then
        return x!.el;
    fi;
    return x;
end;

RECOG.RybaOrder := x -> ProjectiveOrder(RECOG.RybaStrip(x))[1];

# An invariant of the conjugacy class of the involution <t> modulo scalars
# from the field <F>: with t^2 = s^2 * 1, the dimensions of the s- and the
# -s-eigenspaces, as a set since the sign of s is arbitrary. If s is not in
# <F>, both have half the dimension.
RECOG.RybaInvolutionInvariant := function(F, t)
    local s, a;
    t := RECOG.RybaStrip(t);
    s := RootFFE(F, (t^2)[1, 1], 2);
    if s = fail then
        return [NrRows(t) / 2];
    fi;
    a := NrRows(t) - RankMat(t - s * One(t));
    return Set([a, NrRows(t) - a]);
end;

RECOG.RybaEqualModScalars := function(a, b)
    return RECOG.IsScalarMat(RECOG.RybaStrip(a) / RECOG.RybaStrip(b)) <> false;
end;

# Bray elements per round of a centraliser, and the most rounds
RECOG.RybaCentraliserGens := 10;
RECOG.RybaCentraliserRounds := 6;
# random elements per search for an element of even order or a conjugator
RECOG.RybaTries := 200;
# involutions in classes without a stored centraliser to skip before one of
# them gets its own
RECOG.RybaNewClassTries := 20;
# attempts per element before RECOG.RybaSLP gives up
RECOG.RybaAttempts := 3;

# The data for constructive membership in the group generated modulo scalars
# by <stdgens>, whose involution centralisers have the orders <centorders>.
#
# Stored elements (involutions and the nice generators of their centralisers)
# are kept as matrices after <stdgens> in <basis>; <basisslp> computes
# <basis> from <stdgens>. Each call of RECOG.RybaSLP starts afresh with
# memory over <basis>, so that the memory does not grow from call to call.
RECOG.RybaSetup := function(stdgens, centorders)
    local n;
    n := Length(stdgens);
    return rec(
        field := FieldOfMatrixList(stdgens),
        basis := ShallowCopy(stdgens),
        basisslp := StraightLineProgram([List([1 .. n], i -> [i, 1])], n),
        centorders := centorders,
        cents := [] );
end;

# A call: memory generators over the basis and a random source over them.
RECOG.RybaStartCall := function(r)
    local mem;
    mem := GeneratorsWithMemory(r.basis);
    return rec(
        mem := mem,
        basisslp := r.basisslp,
        pr := ProductReplacer(mem, rec(scramble := 30, scramblefactor := 0)) );
end;

# Store the elements <elms> (with memory of the call <c>) in the basis of
# <r>; return their positions. They stay usable in <c> at these positions.
RECOG.RybaStore := function(r, c, elms)
    local n, slp, pos;
    n := Length(r.basis);
    slp := CompositionOfStraightLinePrograms(SLPOfElms(elms), c.basisslp);
    slp := IntegratedStraightLineProgram([r.basisslp, slp]);
    r.basisslp := RestrictOutputsOfSLP(slp, [1 .. n + Length(elms)]);
    pos := [n + 1 .. n + Length(elms)];
    Append(r.basis, List(elms, RECOG.RybaStrip));
    c.mem{pos} := elms;
    return pos;
end;

# Recognise the centraliser of the involution <t> (with memory), store it in
# <r>, and return it; fail if its order is not that of an involution
# centraliser after all rounds of Bray elements.
RECOG.RybaNewCentraliser := function(r, c, t)
    local cgens, round, ri, order, nice, pos;
    cgens := [];
    for round in [1 .. RECOG.RybaCentraliserRounds] do
        Append(cgens, List([1 .. RECOG.RybaCentraliserGens],
            i -> RECOG.CentralisingElementOfInvolution(c.pr, RECOG.RybaOrder,
                                                      t)));
        ri := RecogniseProjectiveGroup(GroupWithGenerators(
                  List(cgens, RECOG.RybaStrip)));
        if IsReady(ri) then
            order := Size(ri);
            Info(InfoRecog, 2, "Ryba: centraliser from ", Length(cgens),
                 " elements has order ", order);
            if order in r.centorders then
                nice := ResultOfStraightLineProgram(SLPforNiceGens(ri), cgens);
                pos := RECOG.RybaStore(r, c, Concatenation([t], nice));
                Add(r.cents, rec(t := pos[1], nice := pos{[2 .. Length(pos)]},
                                 ri := ri, order := order,
                                 invariant :=
                                     RECOG.RybaInvolutionInvariant(r.field, t)));
                return r.cents[Length(r.cents)];
            fi;
        fi;
    od;
    return fail;
end;

# An element with memory equal to <u> modulo scalars, if <u> lies in the
# stored centraliser <cent>; fail otherwise.
RECOG.RybaSolveInCentraliser := function(c, cent, u)
    local slp, m;
    slp := SLPforElement(cent.ri, RECOG.RybaStrip(u));
    if slp = fail then
        return fail;
    fi;
    m := ResultOfStraightLineProgram(slp, c.mem{cent.nice});
    if not RECOG.RybaEqualModScalars(m, u) then
        return fail;
    fi;
    return m;
end;

# An element e with memory such that <s>^e = <u> modulo scalars, for
# involutions <s> and <u>; fail if none is found. In the dihedral group
# generated by s^x and u, with s^x * u = w of odd order 2k+1, conjugation
# by w^(k+1) takes s^x to u.
RECOG.RybaConjugator := function(c, s, u)
    local i, x, w, o;
    for i in [1 .. RECOG.RybaTries] do
        x := Next(c.pr);
        w := s^x * u;
        o := RECOG.RybaOrder(w);
        if IsOddInt(o) then
            return x * w^((o + 1) / 2);
        fi;
    od;
    return fail;
end;

# An element with memory equal to <v> modulo scalars, given an involution
# <u> with memory that <v> centralises; fail if <v> is not found in the
# centraliser. <u> is first conjugated to a stored involution with the same
# class invariant; a new centraliser is computed only if that fails.
RECOG.RybaSolveInCentraliserOf := function(r, c, u, v)
    local invariant, cent, e, m;
    invariant := RECOG.RybaInvolutionInvariant(r.field, u);
    for cent in Filtered(r.cents, cent -> cent.invariant = invariant) do
        e := RECOG.RybaConjugator(c, c.mem[cent.t], u);
        if e <> fail then
            m := RECOG.RybaSolveInCentraliser(c, cent, v^(e^-1));
            if m = fail then
                return fail;
            fi;
            return m^e;
        fi;
    od;
    cent := RECOG.RybaNewCentraliser(r, c, u);
    if cent = fail then
        return fail;
    fi;
    return RECOG.RybaSolveInCentraliser(c, cent, v);
end;

# The <o>/2-th power y of the first element x for which <f>(x) has even
# order o, and x; fail if there is none among RECOG.RybaTries random
# elements. Each centraliser costs a recognition, so y must have the class
# invariant of a stored centraliser, unless there is none yet or
# RECOG.RybaNewClassTries involutions in other classes came first.
RECOG.RybaInvolutionFrom := function(r, c, f)
    local other, i, x, y, o, invariant;
    other := 0;
    for i in [1 .. RECOG.RybaTries] do
        x := Next(c.pr);
        y := f(x);
        o := RECOG.RybaOrder(y);
        if IsEvenInt(o) then
            y := y^(o / 2);
            if IsEmpty(r.cents) or other >= RECOG.RybaNewClassTries then
                return [y, x];
            fi;
            invariant := RECOG.RybaInvolutionInvariant(r.field, y);
            if ForAny(r.cents, cent -> cent.invariant = invariant) then
                return [y, x];
            fi;
            other := other + 1;
        fi;
    od;
    return fail;
end;

# One attempt of the reduction for <g> (without memory): an element with
# memory equal to <g> modulo scalars, or fail.
#
#   z  = power of g h,                    h random
#   y  = power of z^a t,                  a random, t the first stored
#                                         involution
#   y in C(t), z^a in C(y), (g h)^a in C(z^a); then g = a (g h)^a a^-1 h^-1.
RECOG.RybaAttempt := function(r, g)
    local c, zh, t, cent, ya, z, h, a, ymem, zmem, ghmem;
    c := RECOG.RybaStartCall(r);
    if IsEmpty(r.cents) then
        t := RECOG.RybaInvolutionFrom(r, c, x -> x);
        if t = fail or RECOG.RybaNewCentraliser(r, c, t[1]) = fail then
            return fail;
        fi;
    fi;
    cent := r.cents[1];
    t := RECOG.RybaStrip(c.mem[cent.t]);

    zh := RECOG.RybaInvolutionFrom(r, c, x -> g * RECOG.RybaStrip(x));
    if zh = fail then
        return fail;
    fi;
    z := zh[1];
    h := zh[2];
    ya := RECOG.RybaInvolutionFrom(r, c, x -> z^RECOG.RybaStrip(x) * t);
    if ya = fail then
        return fail;
    fi;
    a := ya[2];
    z := z^RECOG.RybaStrip(a);

    ymem := RECOG.RybaSolveInCentraliser(c, cent, ya[1]);
    if ymem = fail then
        return fail;
    fi;
    zmem := RECOG.RybaSolveInCentraliserOf(r, c, ymem, z);
    if zmem = fail then
        return fail;
    fi;
    ghmem := RECOG.RybaSolveInCentraliserOf(r, c, zmem,
                 (g * RECOG.RybaStrip(h))^RECOG.RybaStrip(a));
    if ghmem = fail then
        return fail;
    fi;
    return [a * ghmem * a^-1 * h^-1, c];
end;

# An SLP in the standard generators of <r> that evaluates to <g> modulo
# scalars, or fail.
RECOG.RybaSLP := function(r, g)
    local i, res, slp;
    for i in [1 .. RECOG.RybaAttempts] do
        res := RECOG.RybaAttempt(r, g);
        if res <> fail and RECOG.RybaEqualModScalars(res[1], g) then
            slp := CompositionOfStraightLinePrograms(SLPOfElms([res[1]]),
                                                     res[2].basisslp);
            return RestrictOutputsOfSLP(slp, 1);
        fi;
    od;
    return fail;
end;

SLPforElementFuncsProjective.Ryba := function(ri, x)
    return RECOG.RybaSLP(ri!.ryba, x);
end;

# Make <ri> a leaf for the sporadic simple group <name>, with standard
# generators found by the AtlasRep black-box program as nice generators and
# membership by RECOG.RybaSLP.
RECOG.RybaLeaf := function(ri, name)
    local finder, gm, std, plain, proven, pres, check, r, x;
    if not IsBound(RECOG.RybaCentraliserOrders.(name)) then
        return NeverApplicable;
    fi;
    finder := AtlasProgram(name, "find");
    if finder = fail then
        return NeverApplicable;
    fi;
    gm := Group(ri!.gensHmem);
    gm!.pseudorandomfunc := [rec(
       func := function(ri) return RandomElm(ri, "StdGens", true).el; end,
       args := [ri])];
    std := RunBBoxProgram(finder.program, gm, ri!.gensHmem,
                          rec( orderfunction := RECOG.ProjectiveOrder ));
    if std = fail or std = "timeout" then
        return TemporaryFailure;
    fi;
    std := std.gens;
    plain := List(std, RECOG.RybaStrip);

    # A presentation proves that <std> generates <name> modulo scalars; the
    # check program only tests some relations. Both must be for the
    # standardization of the finder; for J4 the presentation is for another
    # one, and AtlasRep composes it with the restandardization.
    pres := AtlasProgram(name, finder.standardization, "presentation");
    if pres <> fail then
        if not ResultOfStraightLineDecision(pres.program, plain,
                                            RECOG.ProjectiveOrder) then
            return TemporaryFailure;
        fi;
        proven := true;
    else
        check := AtlasProgram(name, finder.standardization, "check");
        if check <> fail and not ResultOfStraightLineDecision(check.program,
                                     plain, RECOG.ProjectiveOrder) then
            return TemporaryFailure;
        fi;
        proven := false;
    fi;

    r := RECOG.RybaSetup(plain, RECOG.RybaCentraliserOrders.(name));
    # The given generators must lie in the group of the standard generators.
    for x in GeneratorsOfGroup(Grp(ri)) do
        if RECOG.RybaSLP(r, x) = fail then
            return TemporaryFailure;
        fi;
    od;

    ri!.ryba := r;
    Setslptonice(ri, SLPOfElms(std));
    Setslpforelement(ri, SLPforElementFuncsProjective.Ryba);
    SetSize(ri, RECOG.SporadicsSizes[Position(RECOG.SporadicsNames, name)]);
    SetFilterObj(ri, IsLeaf);
    SetIsRecogInfoForSimpleGroup(ri, true);
    SetIsRecogInfoForAlmostSimpleGroup(ri, true);
    ri!.comment := Concatenation(name, " (Ryba)");
    SetLeafData(ri, RECOG.LeafDataRyba(name, proven));
    return Success;
end;
