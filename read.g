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
##  Reading the implementation part of the recog package.
##
#############################################################################

# Base
ReadPackage("recog","gap/base/methods.gi");
ReadPackage("recog","gap/base/methsel.gi");
ReadPackage("recog","gap/base/recognition.gi");
ReadPackage("recog","gap/base/kernel.gi");
ReadPackage("recog","gap/base/projective.gi");
ReadPackage("recog","gap/base/presentation.gi");

# Some tools
ReadPackage("recog","gap/utils.gi");

# generic (possible "black box" or "gray box") groups
ReadPackage("recog","gap/generic/TrivialGroup.gi");
ReadPackage("recog","gap/generic/FewGensAbelian.gi");
ReadPackage("recog","gap/generic/KnownNilpotent.gi");

# Permutation groups
ReadPackage("recog","gap/perm/giant.gi");
ReadPackage("recog","gap/perm/largebase.gi");
ReadPackage("recog","gap/SnAnBB.gi");
ReadPackage("recog","gap/generic/SnAnUnknownDegree.gi");

# Matrix groups
ReadPackage("recog","gap/matrix/matimpr.gi");
ReadPackage("recog","gap/matrix/blocks.gi");
ReadPackage("recog","gap/matrix/ppd.gi");
ReadPackage("recog","gap/matrix/classicalforms.gi");
ReadPackage("recog","gap/matrix/classical.gi");
ReadPackage("recog","gap/matrix/slconstr.gi");

# Projective groups
ReadPackage("recog","gap/projective/findnormal.gi");
ReadPackage("recog","gap/projective/c6.gi");
ReadPackage("recog","gap/projective/tensor.gi");
ReadPackage("recog","gap/projective/c3c5.gi");
ReadPackage("recog","gap/projective/d247.gi");
ReadPackage("recog","gap/projective/almostsimple/threeelorders.gi");
ReadPackage("recog","gap/projective/almostsimple.gi");
ReadPackage("recog","gap/projective/almostsimple/lietype.gi");
ReadPackage("recog","gap/projective/almostsimple/hints.gi");
ReadPackage("recog","gap/projective/classicalnatural.gi");
ReadPackage("recog","gap/projective/constructive_recognition/utils/utils.gi");
ReadPackage("recog","gap/projective/constructive_recognition/StandardGenerators.gi");
ReadPackage("recog","gap/projective/constructive_recognition/GoingDown.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Polynomials.gi");
ReadPackage("recog","gap/projective/constructive_recognition/GoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Rewrite.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SL/BaseCase.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SL/GoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SL/DirectGoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SL/Rewrite.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SL/main.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_OddChar/BaseCase.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_OddChar/GoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_OddChar/DirectGoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_OddChar/main.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_EvenChar/BaseCase.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_EvenChar/GoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_EvenChar/DirectGoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Sp_EvenChar/main.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SU/BaseCase.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SU/GoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SU/DirectGoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SU/Rewrite.gi");
ReadPackage("recog","gap/projective/constructive_recognition/SU/main.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Omega/BaseCase.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Omega/GoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Omega/DirectGoingUp.gi");
ReadPackage("recog","gap/projective/constructive_recognition/Omega/main.gi");
ReadPackage("recog","gap/projective/sl2_natural.gi");
ReadPackage("recog","gap/projective/AnSnOnFDPM.gi");

# All the method installations are now here:
ReadPackage("recog","gap/perm.gi");
ReadPackage("recog","gap/matrix.gi");
ReadPackage("recog","gap/projective.gi");
