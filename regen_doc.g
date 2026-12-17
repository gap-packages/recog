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
##  Regenerate parts of the recog documentation from its source code
##
#############################################################################

# We need the precise version of recog contained in the current directory; if
# recog is not yet loaded, that's no problem; otherwise, we need to work a bit
# to verify that this is the case, and otherwise exit with an error Reading
# the implementation part of the recog package.
if not IsBound(GAPInfo.PackagesLoaded.recog) then
    SetPackagePath("recog", "./");
    LoadPackage("recog");
else
    loadedPath := GAPInfo.PackagesLoaded.recog[1];
    # ask bash whether that path corresponds to the current directory
    testPath := DirectoriesSystemPrograms();
    testPath := Filename(testPath, "test");
    res := Process( DirectoryCurrent(), testPath,
                    InputTextNone(), OutputTextNone(),
                    [ GAPInfo.PackagesLoaded.recog[1], "-ef", "." ] );
    if res <> 0 then
        ErrorNoReturn("a different version of recog was already loaded or you ",
                      "started GAP in the wrong directory; try ",
                      "`gap -A regen_doc.g` or `gap -A makedoc.g`");
    fi;
fi;

PlaceDefiningMethod := function(methodsRecord, methodName)
    local method, dir, file, line;
    method := methodsRecord.(methodName);
    dir := Filename(DirectoriesPackageLibrary("recog", ""), "");
    file := method!.filename;
    line := method!.linenumber;
    if StartsWith(file, dir) then
        file := file{[Length(dir)+1..Length(file)]};
    fi;
    return JoinStringsWithSeparator([file, line], ":");
end;

DbsWhichUseMethod := function(methodsRecord, methodName)
    local result, method, methodDbs, types, db, i;
    result := [];
    method := methodsRecord.(methodName);
    methodDbs := [FindHomDbPerm, FindHomDbMatrix, FindHomDbProjective];
    types := ["permutation", "matrix", "projective"];
    for i in [1..Length(methodDbs)] do
        db := methodDbs[i];
        if ForAny(db, x -> Stamp(x.method) = Stamp(method)) then
            Add(result, types[i]);
        fi;
    od;
    return result;
end;

MethodsOutsideDatabases := function()
    local result, methodRecordsNames, collection, collectionName, methodName;
    result := [];
    methodRecordsNames := ["FindHomMethodsGeneric", "FindHomMethodsPerm",
                           "FindHomMethodsMatrix", "FindHomMethodsProjective"];
    for collectionName in methodRecordsNames do
        collection := ValueGlobal(collectionName);
        for methodName in RecNames(collection) do
            if IsEmpty(DbsWhichUseMethod(collection, methodName)) then
                Add(result, [methodName, collectionName]);
            fi;
        od;
    od;
    return result;
end;

# "a", "a and b", "a, b, and c"
JoinWithAnd := function(words)
    local n;
    n := Length(words);
    if n <= 2 then
        return JoinStringsWithSeparator(words, " and ");
    fi;
    return Concatenation(JoinStringsWithSeparator(words{[1 .. n - 1]}, ", "),
                         ", and ", words[n]);
end;

# Every generated piece is a chunk in an .autodoc file, so that AutoDoc sees
# the method chunks inserted; doc/methods.autodoc inserts the pieces.
BeginGeneratedChunk := function(stream, name)
    AppendTo(stream, "@BeginChunk ", name, "\n");
end;

EndGeneratedChunk := function(stream)
    AppendTo(stream, "@EndChunk\n\n");
end;

GenerateMethodsOutsideDatabasesTable := function(stream)
    local m;

    BeginGeneratedChunk(stream, "_methods_unused_table");
    AppendTo(stream, "<Table Align=\"|l|l|l|\">\n");
    AppendTo(stream, "<Caption>Find homomorphism methods outside the ",
             "method databases</Caption>\n");
    AppendTo(stream, "<HorLine/>\n");

    for m in MethodsOutsideDatabases() do
        AppendTo(stream, "<Row>\n");
        AppendTo(stream, "<Item><C>", m[1], "</C></Item>\n");
        AppendTo(stream, "<Item>", Comment(ValueGlobal(m[2]).(m[1])), "</Item>\n");
        AppendTo(stream, "<Item><Ref Subsect=\"", m[1], "\"/></Item>\n");
        AppendTo(stream, "</Row>\n");
        AppendTo(stream, "<HorLine/>\n");
    od;

    AppendTo(stream, "</Table>\n");
    EndGeneratedChunk(stream);
end;

GenerateMethodsTable := function(stream, shortname, desc, db)
    local meth;

    BeginGeneratedChunk(stream, Concatenation("_methods_", shortname, "_table"));
    AppendTo(stream, "<Table Align=\"|l|l|l|l|\">\n");
    AppendTo(stream, "<Caption>", desc, " group find homomorphism methods</Caption>\n");
    AppendTo(stream, "<HorLine/>\n");

    SortBy(db, x -> -x.rank);
    for meth in db do
        AppendTo(stream, "<Row>\n");
        AppendTo(stream, "<Item>", meth.rank, "</Item>\n");
        AppendTo(stream, "<Item><C>", Stamp(meth.method), "</C></Item>\n");
        AppendTo(stream, "<Item>", Comment(meth.method), "</Item>\n");
        AppendTo(stream, "<Item><Ref Subsect=\"", Stamp(meth.method), "\"/></Item>\n");
        AppendTo(stream, "</Row>\n");
        AppendTo(stream, "<HorLine/>\n");
    od;

    AppendTo(stream, "</Table>\n");
    EndGeneratedChunk(stream);
end;

GenerateMethodsList := function(stream, shortname, db)
    local dbsWhichUseMethod, meth;

    BeginGeneratedChunk(stream, Concatenation("_methods_", shortname, "_list"));
    for meth in Set(RecNames(db)) do
        AppendTo(stream, "<Subsection Label=\"", meth, "\">\n");
        AppendTo(stream, "<Heading><C>", meth, "</C></Heading>\n");
        # Where is this method used?
        AppendTo(stream, "This method is defined in <F>", PlaceDefiningMethod(db, meth), "</F>.");
        AppendTo(stream, "<P/>\n");
        dbsWhichUseMethod := DbsWhichUseMethod(db, meth);
        if not IsEmpty(dbsWhichUseMethod) then
            AppendTo(stream, "This method is used for recognizing ",
                     JoinWithAnd(dbsWhichUseMethod), " groups.");
        else
            AppendTo(stream, "This method is in no method database, so only ",
                     "other methods call it, directly or through a hint (see ",
                     "Section <Ref Sect=\"hintsystem\"/>).");
        fi;
        AppendTo(stream, "<P/>\n");
        AppendTo(stream, "@InsertChunk ", meth, "\n");
        AppendTo(stream, "</Subsection>\n");
    od;
    EndGeneratedChunk(stream);
end;

stream := OutputTextFile("doc/_methods.autodoc", false);
SetPrintFormattingStatus(stream, false);

GenerateMethodsTable(stream, "matrix", "Matrix", FindHomDbMatrix);
GenerateMethodsTable(stream, "perm", "Permutation", FindHomDbPerm);
GenerateMethodsTable(stream, "proj", "Projective", FindHomDbProjective);

GenerateMethodsOutsideDatabasesTable(stream);

GenerateMethodsList(stream, "generic", FindHomMethodsGeneric);
GenerateMethodsList(stream, "matrix", FindHomMethodsMatrix);
GenerateMethodsList(stream, "perm", FindHomMethodsPerm);
GenerateMethodsList(stream, "proj", FindHomMethodsProjective);

CloseStream(stream);
