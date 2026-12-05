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
##  Constructive recognition of orthogonal groups in their natural
##  representation
##
#############################################################################

# StandardGenerators of [EHNPR] (see ../GoingDown.gi), 'Outline of the
# algorithm', for Omega^+-(d,q), d >= 8 even, and Omega(d,q), d >= 7 odd
# and q odd: GoingDown to Omega^+-(8,q) (none for d = 7), FinalDescent to
# Omega^+(6,q), and GoingUp (see GoingUp.gi). [EHNPR] needs d >= 8.
# Degrees 5 and 6 are left to RECOG.FindStdGens_SmallOmega, Omega^-(4,q)
# and Omega(3,q) to RECOG.FindStdGens_RankOneOmega; Omega^+(4,q), a
# central product of two SL(2,q), is not supported. The type comes from
# the parity of d and the discriminant resp., for q even, the Arf
# invariant of the invariant form.
# A FinalDescent which uses up its random selections restarts GoingDown,
# which has no naming test, and so does a terminal group which is not
# absolutely irreducible, see RECOG.ClassicalInvariantFormFromDescent.
# <G> gets fresh memory unless its generators are their own memory slots
# (see RECOG.GroupWithOwnMemory).
# Returns a record with the following components:
#  - `type`: "O+", "O-" or "O"
#  - `slpstd`: SLP in the generators of <G> for the standard generators of
#    Omega(d,q) of that type, as in RECOG.ClassicalStandardGenerators,
#    relative to bas
#  - `bas`: a standard basis for a multiple of the form of <G>, as a matrix
#  - `basi`: its inverse
RECOG.FindStdGens_Omega := function(G)
  local f, d, gens, ftype, form, down, n, B8, init, type, slp, bas, up, c;

  f := FieldOfMatrixGroup(G);
  d := DimensionOfMatrixGroup(G);
  if IsEvenInt(Size(f)) and IsOddInt(d) then
    ErrorNoReturn("RECOG.FindStdGens_Omega: odd degree needs odd q");
  fi;
  if d < 3 then
    ErrorNoReturn("RECOG.FindStdGens_Omega: the degree must be at least 3");
  fi;
  G := RECOG.GroupWithOwnMemory(G);
  gens := StripMemory(GeneratorsOfGroup(G));

  # for d even, the form does not depend on the type, and neither do the
  # parameters of GoingDown
  ftype := "O+";
  if IsOddInt(d) then
    ftype := "O";
  fi;
  form := fail;
  if d <= 8 then
    form := RECOG.ClassicalInvariantForm(ftype, gens, f);
  fi;
  if d < 7 then
    type := ftype;
    if IsEvenInt(d) then
      type := RECOG.FormOrthogonalType(form, IdentityMat(d, f));
    fi;
    # Omega^+(4,q) is the central product of two SL(2,q), acting
    # irreducibly as the tensor product of their natural modules. It is
    # not quasisimple, so it is no leaf: the tree splits it by that tensor
    # decomposition into two PSL(2,q).
    if d = 4 and type = "O+" then
      ErrorNoReturn("RECOG.FindStdGens_Omega: Omega^+(4,q) is not ",
                    "supported");
    elif d < 5 then
      return RECOG.FindStdGens_RankOneOmega(G, type, form);
    fi;
    return RECOG.FindStdGens_SmallOmega(G, type, form);
  fi;

  repeat
    init := fail;
    if d > 8 then
      Info(InfoRecog_ClassicalNatural, 1, "Omega_n: going down in Omega(",
           d, ",", Size(f), ")");
      down := RECOG.GoingDown(G, ftype, RECOG.GoingDownRandomBound);
      if form = fail then
        form := RECOG.ClassicalInvariantFormFromDescent(ftype, gens, f, down);
      fi;
    else
      down := rec( gens := gens, slp := SLPOfElms(GeneratorsOfGroup(G)),
                   bas := IdentityMat(d, f) );
    fi;
    if form <> fail then
      n := Minimum(d, 8);
      B8 := down.bas{[1 .. n]};
      Info(InfoRecog_ClassicalNatural, 1, "Omega_n: base case O+(6,",
           Size(f), ")");
      init := RECOG.Omega_FinalDescent(down.gens, f,
                  RECOG.FormRestriction(form, B8), RECOG.GoingDownRandomBound);
    fi;
  until init <> fail;
  type := ftype;
  if IsEvenInt(d) then
    type := RECOG.FormOrthogonalType(form, IdentityMat(d, f));
  fi;
  slp := CompositionOfStraightLinePrograms(init.slp, down.slp);
  bas := Concatenation(init.bas * B8, down.bas{[n + 1 .. d]});

  Info(InfoRecog_ClassicalNatural, 1, "Omega_n: going up");
  # Use the already known form in the descent basis, with beta(e_1,f_1)=1.
  ConvertToMatrixRep(bas, f);
  form := RECOG.FormRestriction(form, bas);
  c := form.gram[1, 2];
  form.gram := form.gram / c;
  ConvertToMatrixRep(form.gram, f);
  if IsBound(form.quad) then
    form.quad := form.quad / c;
    ConvertToMatrixRep(form.quad, f);
  fi;
  up := RECOG.Omega_GoingUp(G, type,
            rec( slp := slp, bas := bas, n := 6, form := form ));
  return rec( type := type, slpstd := up.slp, bas := up.bas,
              basi := up.bas^-1 );
end;
