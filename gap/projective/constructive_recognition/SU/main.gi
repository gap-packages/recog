#############################################################################
##
##  This file is part of recog, a package for the GAP computer algebra system
##  which provides a collection of methods for the constructive recognition
##  of groups.
##
##  This file's authors include Max Horn, Daniel Rademacher.
##
##  Copyright of recog belongs to its developers whose names are too numerous
##  to list here. Please refer to the COPYRIGHT file for details.
##
##  SPDX-License-Identifier: GPL-3.0-or-later
##
##
##  Constructive recognition of special unitary groups in their natural
##  representation
##
#############################################################################

# StandardGenerators of [EHNPR] (see ../GoingDown.gi), 'Outline of the
# algorithm', for SU(d,q0), d >= 3 (d >= 4 for q0 = 2):
# RECOG.FindStdGensSUBase for d <= 4 and q0 <> 2, otherwise GoingDown to
# the terminal degree, SU(6,q0) or SU(10,2) (none below it), FinalDescent
# to SU(4,q0), and GoingUp (see GoingUp.gi).
# Returns a record with the following components:
#  - `slpstd`: SLP in the generators of <G> for the standard generators of
#    SU(d,q0), as in RECOG.ClassicalStandardGenerators, relative to bas
#  - `bas`: a standard basis for a multiple of the form of <G>, as a matrix
#  - `basi`: its inverse
RECOG.FindStdGens_SU := function(G)
  local f, q, d, down, n, init, slp, bas, up;

  f := FieldOfMatrixGroup(G);
  q := Size(f);
  d := DimensionOfMatrixGroup(G);
  if d < 3 or (d = 3 and q = 4) then
    ErrorNoReturn("RECOG.FindStdGens_SU: the degree must be at least 3, ",
                  "and at least 4 for q0 = 2");
  fi;
  if not IsObjWithMemory(GeneratorsOfGroup(G)[1]) then
    G := GroupWithMemory(G);
  fi;

  if d <= 4 and q <> 4 then
    init := RECOG.FindStdGensSUBase(StripMemory(GeneratorsOfGroup(G)), f);
    return rec( slpstd := init.slp, bas := init.bas,
                basi := init.bas^-1 );
  fi;

  # GoingDown does not name the terminal group, SU(6,q0) or a proper
  # subgroup, on which the final descent may fail
  repeat
    if d < RECOG.GoingDownParameters("SU", q).terminal then
      down := rec( gens := StripMemory(GeneratorsOfGroup(G)),
                   slp := SLPOfElms(GeneratorsOfGroup(G)),
                   bas := IdentityMat(d, f) );
    else
      Info(InfoRecog_ClassicalNatural, 1, "SU_n: going down in SU(", d, ",",
           RootInt(q, 2), ")");
      down := RECOG.GoingDown(G, "SU", RECOG.GoingDownRandomBound);
    fi;
    init := RECOG.SU_FinalDescent(down.gens, f, RECOG.GoingDownRandomBound);
  until init <> fail;
  n := NrRows(down.gens[1]);
  slp := CompositionOfStraightLinePrograms(init.slp, down.slp);
  bas := Concatenation(init.bas * down.bas{[1 .. n]},
                       down.bas{[n + 1 .. d]});

  Info(InfoRecog_ClassicalNatural, 1, "SU_n: going up");
  up := RECOG.SU_GoingUp(G, rec( slp := slp, bas := bas, n := 4 ));
  return rec( slpstd := up.slp, bas := up.bas, basi := up.bas^-1 );
end;
