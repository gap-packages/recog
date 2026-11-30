#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  This file's authors include Max Horn.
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

# Whether RECOG.FindStdGens_Omega goes up by RECOG.Omega_DirectGoingUp, in
# one step, instead of RECOG.GoingUp
RECOG.Omega_UseDirectGoingUp := true;

# StandardGenerators of [EHNPR] (see ../GoingDown.gi), 'Outline of the
# algorithm', for Omega^+-(d,q), d >= 8 even, and Omega(d,q), d >= 9 odd
# and q odd: GoingDown to Omega^+-(8,q), FinalDescent to Omega^+(6,q), and
# GoingUp (see ../GoingUp.gi and DirectGoingUp.gi). The type comes from the
# parity of d and the discriminant resp., for q even, the Arf invariant of
# the invariant form.
# A FinalDescent which uses up its random selections restarts GoingDown,
# which has no naming test, and so does a terminal group which is not
# absolutely irreducible, see RECOG.ClassicalInvariantFormFromDescent.
# Returns a record with the following components:
#  - `type`: "O+", "O-" or "O"
#  - `slpstd`: SLP in the generators of <G> for the standard generators of
#    Omega(d,q) of that type, as in RECOG.ClassicalStandardGenerators,
#    relative to bas
#  - `bas`: a standard basis for a multiple of the form of <G>, as a matrix
#  - `basi`: its inverse
RECOG.FindStdGens_Omega := function(G)
  local f, d, gens, ftype, form, down, B8, init, type, slp, bas, up;

  f := FieldOfMatrixGroup(G);
  d := DimensionOfMatrixGroup(G);
  if IsEvenInt(Size(f)) and IsOddInt(d) then
    ErrorNoReturn("RECOG.FindStdGens_Omega: odd degree needs odd q");
  fi;
  if d < 8 then
    ErrorNoReturn("RECOG.FindStdGens_Omega: the degree must be at least 8");
  fi;
  if not IsObjWithMemory(GeneratorsOfGroup(G)[1]) then
    G := GroupWithMemory(G);
  fi;
  gens := StripMemory(GeneratorsOfGroup(G));

  # for d even, the form does not depend on the type, and neither do the
  # parameters of GoingDown
  ftype := "O+";
  if IsOddInt(d) then
    ftype := "O";
  fi;
  form := fail;
  if d = 8 then
    form := RECOG.ClassicalInvariantForm(ftype, gens, f);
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
      B8 := down.bas{[1 .. 8]};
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
  bas := Concatenation(init.bas * B8, down.bas{[9 .. d]});

  Info(InfoRecog_ClassicalNatural, 1, "Omega_n: going up");
  bas := RECOG.Form_CompleteStandardBasis(form, type, bas, 6);
  if RECOG.Omega_UseDirectGoingUp then
    up := RECOG.Omega_DirectGoingUp(G, type,
              rec( slp := slp, bas := bas, n := 6 ));
  else
    up := RECOG.GoingUp(G, type, rec( slp := slp, bas := bas, n := 6 ));
  fi;
  return rec( type := type, slpstd := up.slp, bas := up.bas,
              basi := up.bas^-1 );
end;
