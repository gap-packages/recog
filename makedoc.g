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
##  This files builds the documentation of the recog package. Running it
##  requires the GAPDoc and AutoDoc GAP packages, as well as pdflatex.
##
##  Run it with GAP from within the package directory.
##
#############################################################################

if fail = LoadPackage("AutoDoc", ">= 2026.03.17") then
    ErrorNoReturn("AutoDoc 2026.03.17 or newer is required");
fi;

Read("regen_doc.g");

scan_dirs := [
    "doc",
    "gap",
    ];

AutoDoc(rec(
    # the order of these files is the order of their chapters
    autodoc := rec(
        files := [
            "doc/methods.autodoc",
            "doc/howtowritearecogmethod.autodoc",
            ],
        scan_dirs := scan_dirs,
        ),
    gapdoc := rec( scan_dirs := scan_dirs ),
    scaffold := rec(
        bib := "recog",
        includes := [
            "intro.xml",
            "status.xml",
            "user.xml",
            "recognition.xml",
            "methsel.xml",
            "_AutoDocMainFile.xml",
            "misc.xml",
            ],
        ),
));
