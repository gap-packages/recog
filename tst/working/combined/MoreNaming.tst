#
# This file contains additional tests for the naming (= non-constructive
# recognition) algorithms implemented in the RecogniseClassical function,
# focused on testing exceptions.
#
gap> oldOrbInfoLevel:=InfoLevel(InfoOrb);;
gap> oldRecogInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoOrb, 0); # silence `Have 37776 points` info messages
gap> SetInfoLevel(InfoRecog, 0); # silence RecognizeGroup

# Read some helper functions
gap> ReadPackage("recog", "tst/naming.g");
true

#
# The first set of groups to test are in Table 13 of [NP98],
# that is generic individual nearly simple examples.
#

#
# Define group 2.A7 with d=4 and p=q \ge 23. These groups have
# ppd(4,q;e_i)-elements for e1=3, e2=4, but not lppd(4,q;4)-elements
#
gap> grp := Group([ [[  0, 1, 0, 0 ],
>                    [ -1, -1, 0, 0 ],
>                    [  0, 0, 0, 1 ],
>                    [  0, 0, -1, -1 ]],
>                   [[  0, 1, 0, 0 ],
>                    [  0, 0, 1, 0 ],
>                    [  0, 21, -1, -1 ],
>                    [  1, 1, -7, 0  ]]] * Z(29)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "2.A7" in ri.possibleNearlySimple;
true
gap> grp := Group([ [[  0, 1, 0, 0 ],
>                    [ -1, -1, 0, 0 ],
>                    [  0, 0, 0, 1 ],
>                    [  0, 0, -1, -1 ]],
>                   [[  0, 1, 0, 0 ],
>                    [  0, 0, 1, 0 ],
>                    [  0, 24, -1, -1 ],
>                    [  1, 1, 25, 0  ]]] * Z(43)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "2.A7" in ri.possibleNearlySimple;
true

#
# Group A7 Source: Atlas Matrix representation of dim 4a over GF(2)
# ppd(4,2;e_i)-elements for e1=3, e2=4, p=2, but |A7| <> |SL(4,2)|
#
gap>  grp := Group( [ [[0,1,0,0],
>                      [1,1,0,0],
>                      [0,0,0,1],
>                      [0,0,1,1]],
>                     [[0,0,1,0],
>                      [0,1,1,0],
>                      [1,0,1,1],
>                      [0,1,1,1]]]*Z(2));;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "A7" in ri.possibleNearlySimple;
true

#
# Group M11 Source: Atlas  Matrix representation of dim 5a over GF(3)
# ppd(5,3;e_i)-elements for e1=4, e2=5, p=3, but not elements of order 121, 13
#
gap> grp := Group( [ [
>                    [0,1,2,0,0],
>                    [1,2,2,1,1],
>                    [0,2,2,1,1],
>                    [2,0,1,1,2],
>                    [2,1,1,1,0]],
>                   [[0,0,1,0,1],
>                    [2,2,1,1,0],
>                    [1,1,1,1,1],
>                    [2,1,2,2,0],
>                    [1,1,0,1,2]]]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "M11" in ri.possibleNearlySimple;
true

#
# Group M11 Source: Atlas  Matrix representation of dim 5b over GF(3)
# ppd(5,3;e_i)-elements for e1=4, e2=5, p=3, but not elements of order 121, 13
#
gap> grp := Group( [ [[0,1,0,2,2],
>                     [1,2,2,0,1],
>                     [2,2,2,1,1],
>                     [0,1,1,1,1],
>                     [0,1,1,2,0]],
>                    [[0,2,2,0,2],
>                     [1,0,0,2,0],
>                     [0,0,2,1,1],
>                     [1,2,0,0,0],
>                     [0,2,1,1,2]]]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "M11" in ri.possibleNearlySimple;
true

#
# Group 2.M12 Source: Atlas  Matrix representation of dim 6 over GF(3)
# ppd(6,3;e_i)-elements for e1=4, e2=5, p=3, but not elements of order 121, 7
#
gap> grp := Group( [ [[0,2,0,0,0,0],
>                     [2,0,0,0,0,0],
>                     [0,0,0,2,0,0],
>                     [0,0,2,0,0,0],
>                     [1,2,0,0,2,0],
>                     [0,0,1,2,0,2]],
>                    [[0,0,2,0,0,0],
>                     [0,1,1,0,0,0],
>                     [1,0,2,0,0,0],
>                     [0,0,0,0,2,0],
>                     [0,0,0,0,0,2],
>                     [0,0,0,1,0,0]]]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "2.M12" in ri.possibleNearlySimple;
true

# Group  M23 Source: Atlas  Matrix representation of dim 11a over GF(2)
# ppd(11,2;e_i)-elements for e1=10, e2=11, p=2, but not ppd(11,2;e): 5<e<10
#
gap> grp := Group( [  [
>                       [0,1,0,0,0,0,0,0,0,0,0],
>                       [1,0,0,0,0,0,0,0,0,0,0],
>                       [0,0,1,0,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,1,0,0,0,0,0],
>                       [0,0,1,0,1,0,0,1,1,1,1],
>                       [0,0,0,1,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,1,0,0,0,0],
>                       [0,0,0,0,0,0,0,1,1,0,0],
>                       [0,0,0,0,0,0,0,0,1,0,0],
>                       [0,0,0,0,0,0,0,0,1,1,0],
>                       [0,0,0,0,0,0,0,0,0,0,1]],
>                      [[0,1,1,1,0,1,0,0,0,0,0],
>                       [0,0,0,0,1,1,0,0,1,0,0],
>                       [1,1,0,1,0,0,0,0,1,1,0],
>                       [0,1,0,0,0,1,0,0,1,1,0],
>                       [0,0,0,0,0,0,1,1,1,0,1],
>                       [0,0,0,0,0,1,0,1,1,1,0],
>                       [0,0,0,1,0,1,0,0,1,1,1],
>                       [0,0,0,0,0,1,0,0,0,0,0],
>                       [0,0,0,0,0,0,0,1,1,0,0],
>                       [0,0,0,0,0,0,0,0,1,0,0],
>                       [0,0,0,0,0,0,0,0,1,1,1] ]]*Z(2));;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "M23" in ri.possibleNearlySimple;
true

#
#  M23 — Matrix representation of dim 11b over GF(2)
# ppd(11,2;e_i)-elements for e1=10, e2=11, p=2, but not ppd(11,2;e): 5<e<10
#
gap> grp := Group( [  [
>                       [0,1,0,0,0,0,0,0,0,0,0],
>                       [1,0,0,0,0,0,0,0,0,0,0],
>                       [0,0,1,0,1,0,0,0,0,0,0],
>                       [0,0,0,0,0,1,0,0,0,0,0],
>                       [0,0,0,0,1,0,0,0,0,0,0],
>                       [0,0,0,1,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,1,0,0,0,0],
>                       [0,0,0,0,1,0,0,1,0,0,0],
>                       [0,0,0,0,1,0,0,1,1,1,0],
>                       [0,0,0,0,1,0,0,0,0,1,0],
>                       [0,0,0,0,1,0,0,0,0,0,1]],
>                      [[0,0,1,0,0,0,0,0,0,0,0],
>                       [0,0,0,0,1,0,0,0,0,0,0],
>                       [1,0,0,0,0,0,0,0,0,0,0],
>                       [1,1,1,0,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,1,0,0,0,0],
>                       [0,1,1,0,0,0,1,0,0,1,1],
>                       [1,0,1,1,0,0,0,0,0,0,0],
>                       [0,0,0,1,1,1,1,0,0,1,1],
>                       [0,1,1,0,0,0,0,1,0,1,1],
>                       [0,1,1,0,1,0,1,1,1,0,1],
>                       [1,0,1,1,0,0,1,0,0,0,1]]]*Z(2));;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "M23" in ri.possibleNearlySimple;
true

#
# Group M24. Source: ATLAS, Matrix representation of dim 11a over GF(2)
# ppd(11,2;e_i)-elements for e1=10, e2=11, p=2, but not ppd(11,2;e): 5<e<10
#
gap> grp := Group( [  [
>                       [0,1,0,0,0,0,0,0,0,0,0],
>                       [1,0,0,0,0,0,0,0,0,0,0],
>                       [0,0,0,1,0,0,0,0,0,0,0],
>                       [0,0,1,0,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,1,0,0,0,0,0],
>                       [0,0,0,0,1,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,0,1,0,0,0],
>                       [0,0,0,0,0,0,1,0,0,0,0],
>                       [0,0,0,0,0,0,0,0,0,1,0],
>                       [0,0,0,0,0,0,0,0,1,0,0],
>                       [0,0,1,1,0,0,0,0,1,1,1]],
>                       [[0,0,1,0,0,0,0,0,0,0,0],
>                       [0,1,1,0,0,0,0,0,0,0,0],
>                       [1,0,1,0,0,0,0,0,0,0,0],
>                       [0,0,0,0,1,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,1,0,0,0,0],
>                       [1,0,1,1,1,1,0,0,0,0,0],
>                       [0,0,0,1,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,0,0,1,0,0],
>                       [0,0,0,0,0,0,0,0,0,0,1],
>                       [1,0,0,0,0,0,0,0,0,1,0],
>                       [0,0,0,0,0,0,0,1,0,0,0]]]*Z(2));;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "M24" in ri.possibleNearlySimple;
true

#
# Group M24. Source ATLAS: Matrix representation of dim 11b over GF(2)
# ppd(11,2;e_i)-elements for e1=10, e2=11, p=2, but not ppd(11,2;e): 5<e<10
#
gap> grp := Group( [  [
>                       [0,1,0,0,0,0,0,0,0,0,0],
>                       [1,0,0,0,0,0,0,0,0,0,0],
>                       [0,0,0,1,0,0,0,0,0,0,0],
>                       [0,0,1,0,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,1,0,0,0,0,0],
>                       [0,0,0,0,1,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,1,0,0,0,0],
>                       [0,0,0,0,0,0,0,0,1,0,0],
>                       [0,0,0,0,0,0,0,1,0,0,0],
>                       [0,0,0,0,0,0,0,0,0,0,1],
>                       [0,0,0,0,0,0,0,0,0,1,0]],
>                      [[0,0,1,0,0,0,0,0,0,0,0],
>                       [0,1,1,0,0,0,0,0,0,0,0],
>                       [1,0,1,0,0,0,0,0,0,0,0],
>                       [0,0,0,0,1,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,1,0,0,0,0],
>                       [0,0,0,0,0,0,0,1,0,0,0],
>                       [0,0,0,1,0,0,0,0,0,0,0],
>                       [0,0,0,0,0,0,0,0,0,1,0],
>                       [1,0,1,1,0,1,1,1,1,0,0],
>                       [0,0,0,0,0,1,0,0,0,0,0],
>                       [1,0,0,1,0,1,1,1,0,0,1]]]*Z(2));;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "M24" in ri.possibleNearlySimple;
true

#
# Group 6.Suz. Source ATLAS: Matrix representation of dim 12 over GF(7)
# ppd(12,7;e_i)-elements for e1=10, e2=12, p=7, not large ppds
#
gap> grp := Group( [  [
>      [0,2,0,0,0,0,0,0,0,0,0,0],
>      [5,0,0,0,0,0,0,0,0,0,0,0],
>      [0,0,0,2,0,0,0,0,0,0,0,0],
>      [0,0,5,0,0,0,0,0,0,0,0,0],
>      [0,0,0,0,0,2,0,0,0,0,0,0],
>      [0,0,0,0,5,0,0,0,0,0,0,0],
>      [0,0,0,0,0,0,0,0,2,0,0,0],
>      [0,0,0,0,0,0,0,0,0,2,0,0],
>      [0,0,0,0,0,0,5,0,0,0,0,0],
>      [0,0,0,0,0,0,0,5,0,0,0,0],
>      [0,0,0,0,0,0,0,0,0,0,0,2],
>      [0,0,0,0,0,0,0,0,0,0,5,0]
>      ]*Z(7),
>      [
>      [5,2,5,0,0,4,0,0,4,0,0,6],
>      [3,2,0,0,0,3,0,0,0,6,0,5],
>      [5,0,0,0,0,1,0,0,3,3,0,0],
>      [0,0,0,0,5,6,0,0,3,2,0,2],
>      [0,0,0,0,0,3,5,0,1,1,0,3],
>      [0,0,0,0,0,1,0,5,3,2,0,3],
>      [0,0,0,5,0,5,0,0,3,4,0,2],
>      [0,0,0,0,0,4,0,0,4,5,0,4],
>      [0,0,0,0,0,0,0,0,4,6,5,1],
>      [0,0,0,0,0,0,0,0,0,5,0,0],
>      [0,0,0,0,0,0,0,0,1,1,0,6],
>      [0,0,0,0,0,0,0,0,0,0,0,5]
>      ]*Z(7)] );;
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
"unknown"

#
# Now come groups of type PSL(2,r)
# These groups have ppd(d,q;e_i) elements for e2=e1+1 and are listed in
# where e2=1/2(r-1).
# Tables 3, 14 of [NP98].
#
# A single run reports PSL(2,23) with probability about 0.93, so 80 of 100
# runs fail to do so with probability below 10^-4.
#

# PSL(2,23) gens := AtlasGenerators("L2(23)", 2); 11a
# they have no ppd(11,q; e)-elements for e <> e1, e2.
gap> grp := Group(
> [ [ [ 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
>     [ 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0 ] ],
> [ [ 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0 ],
>     [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0 ],
>     [ 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1 ],
>     [ 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1 ] ] ]*Z(2));;
gap> Number([1..100], i -> "PSL(2,23)" in RECOG.ClassicalNamingState(grp).possibleNearlySimple) >= 80;
true

# PSL(2,23) gens := AtlasGenerators("L2(23)", 2); 11a
# they have no ppd(11,q; e)-elements for e <> e1, e2.
# where e2=1/2(r-1).
# Tables 3, 14 of [NP98].
gap> grp := Group(
> [ [ [ 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
>     [ 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ],
>     [ 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0 ],
>     [ 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1 ] ],
> [ [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0 ],
>     [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 ],
>     [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
>     [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1 ] ] ]*Z(2)^0);;
gap> Number([1..100], i -> "PSL(2,23)" in RECOG.ClassicalNamingState(grp).possibleNearlySimple) >= 80;
true

# PSL(2,23) 22a
# this group preserves a non-trivial from, so is not an example
gap> grp := Group(  [
>     [ [ 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 2, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 ],
>       [ 2, 2, 2, 2, 1, 1, 2, 0, 2, 0, 1, 1, 2, 1, 1, 1, 2, 0, 0, 2, 1, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0 ] ],
>     [ [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 2, 2, 2, 1, 2, 2, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 2, 0, 2, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 2, 2, 1, 2, 1, 0, 0, 2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 1, 2, 1, 0, 2 ],
>       [ 0, 1, 2, 0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 2, 1, 0, 2, 2, 1, 0, 2, 0 ],
>       [ 2, 0, 0, 2, 2, 0, 2, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 1, 2, 2, 1, 2 ],
>       [ 2, 2, 2, 1, 1, 0, 2, 1, 1, 0, 2, 0, 1, 2, 0, 2, 2, 2, 1, 0, 2, 1 ] ] ]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,23)" in ri.possibleNearlySimple;
false

# PSL(2,23) 17a
# this group preserves a non-trivial from, so is not an example
gap> grp := Group( [
>     [ [ 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
>       [ Z(23)^21, Z(23)^10, Z(23)^21, Z(23)^10, Z(23)^6, Z(23)^17, Z(23)^4, Z(23)^17, Z(23)^15, Z(23)^6, Z(23)^19, 1, Z(23)^7, Z(23)^8, Z(23)^11, 1, Z(23)^18 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ] ],
>     [ [ Z(23)^7, Z(23)^11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ Z(23)^14, Z(23)^3, Z(23)^18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0 ],
>       [ Z(23)^11, Z(23)^17, Z(23)^12, Z(23)^15, Z(23)^15, Z(23)^14, Z(23)^14, Z(23)^20, 0, Z(23)^13, 1, 1, Z(23)^19, Z(23)^10, Z(23)^11, Z(23)^19, Z(23)^17 ],
>       [ Z(23)^18, Z(23)^10, Z(23)^9, 1, Z(23)^12, Z(23)^17, Z(23)^14, Z(23)^12, Z(23)^8, Z(23)^16, Z(23)^14, Z(23)^16, Z(23)^4, Z(23)^15, Z(23)^15, Z(23)^16, Z(23)^20 ],
>       [ Z(23)^17, Z(23)^6, Z(23)^17, Z(23)^15, Z(23)^19, Z(23)^3, Z(23)^7, Z(23)^20, Z(23)^19, Z(23)^6, Z(23)^5, Z(23)^14, Z(23)^5, Z(23)^7, Z(23)^6, Z(23)^19, Z(23)^3 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ Z(23)^9, Z(23)^15, Z(23)^3, Z(23)^7, 1, Z(23)^19, Z(23)^10, Z(23), Z(23)^12, Z(23)^20, Z(23)^16, Z(23)^7, Z(23), Z(23)^19, Z(23)^6, Z(23)^16, Z(23)^9 ] ] ]*Z(23)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,23)" in ri.possibleNearlySimple;
false
gap> ri.isNotPSL;
true

# PSL(2,23) 19a
# this group preserves a non-trivial from, so is not an example
gap> grp := Group(
> [
>     [ [ 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>       [ Z(23)^8, Z(23)^8, Z(23)^3, Z(23)^13, Z(23)^3, Z(23)^16, Z(23)^6, Z(23)^21, Z(23)^10, Z(23)^16, Z(23)^14, Z(23)^12, Z(23)^20, 0, Z(23)^6, Z(23)^20, Z(23)^2, Z(23)^5, Z(23)^14 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>       [ Z(23)^5, Z(23)^5, Z(23)^3, Z(23)^5, Z(23)^15, Z(23)^13, Z(23), Z(23)^2, Z(23)^6, Z(23)^17, Z(23)^8, Z(23)^15, Z(23)^12, 0, Z(23)^20, Z(23)^8, Z(23)^9, Z(23)^14, Z(23)^8 ],
>       [ 1, 1, Z(23)^12, Z(23)^9, Z(23)^2, Z(23)^15, Z(23)^10, Z(23), 0, Z(23)^20, Z(23)^5, Z(23)^15, 0, Z(23)^11, Z(23)^7, Z(23)^13, Z(23)^13, Z(23)^4, Z(23)^5 ] ],
>     [ [ Z(23)^11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ Z(23)^2, Z(23)^11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 ],
>       [ Z(23)^4, Z(23)^10, Z(23)^8, Z(23)^8, Z(23), Z(23)^14, Z(23)^17, Z(23)^9, Z(23)^16, Z(23)^8, Z(23)^21, Z(23)^11, Z(23)^2, Z(23), Z(23)^8, Z(23)^3, Z(23)^8, Z(23)^15, Z(23)^2 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ Z(23)^6, 0, Z(23)^10, 0, Z(23)^18, Z(23)^9, Z(23)^15, Z(23)^20, Z(23)^11, Z(23)^7, Z(23)^5, Z(23)^4, Z(23)^19, Z(23)^13, Z(23)^5, Z(23)^14, Z(23)^19, Z(23)^3, Z(23)^15 ],
>       [ 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
>       [ Z(23)^10, Z(23)^5, Z(23)^9, Z(23)^10, 0, Z(23)^4, 0, Z(23)^8, Z(23)^20, Z(23)^7, 1, Z(23)^8, Z(23), Z(23)^15, Z(23)^13, Z(23)^13, Z(23)^4, Z(23)^8, 1 ] ] ]*Z(23)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,23)" in ri.possibleNearlySimple;
false
gap> ri.isNotPSL;
true

# PSL(2,11) 5a
gap> grp := Group(
>   [
>     [ [ 0, 1, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ 0, 0, 1, 2, 1 ] ],
>     [ [ 0, 0, 1, 0, 0 ],
>       [ 1, 0, 2, 0, 0 ],
>       [ 1, 1, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1 ],
>       [ 1, 2, 2, 2, 2 ] ] ]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,11)" in ri.possibleNearlySimple;
true

# PSL(2,11) 5b
gap> grp := Group(
>   [
>     [ [ 0, 1, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ 1, 2, 0, 0, 1 ] ],
>     [ [ 2, 1, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ 2, 2, 1, 0, 0 ],
>       [ 0, 0, 0, 0, 1 ],
>       [ 1, 0, 1, 2, 2 ] ] ]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,11)" in ri.possibleNearlySimple;
true

# PSL(2,11) 5a over GF(4)
# This group preserves a form, so is not an example
gap> z:=Z(4);;
gap> grp := Group(
>   [
>     [ [ 0, 1, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ z^2, z^2, 1, 1, 1 ] ],
>     [ [ 0, 0, 1, 0, 0 ],
>       [ z, z^2, z^2, 0, 0 ],
>       [ z^2, z, z^2, 0, 0 ],
>       [ 0, 0, 0, 0, 1 ],
>       [ z^2, z^2, z^2, 1, 1 ] ] ]*z^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,11)" in ri.possibleNearlySimple;
false
gap> ri.isNotPSL;
true

# PSL(2,11) 5b over GF(4)
# This group preserves a form, so is not an example
gap> z:=Z(4);;
gap> grp := Group(
>   [
>     [ [ 0, 1, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ z, z, 1, 1, 1 ] ],
>     [ [ 0, 0, 1, 0, 0 ],
>       [ z^2, z, z, 0, 0 ],
>       [ z, z^2, z, 0, 0 ],
>       [ 0, 0, 0, 0, 1 ],
>       [ z, z, z, 1, 1 ] ] ]*z^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,11)" in ri.possibleNearlySimple;
false
gap> ri.isNotPSL;
true

# PSL(2,11) 5a over GF(5)
# This group is over q=5 and not possible as
gap> grp := Group(
>   [
>     [ [ 0, 1, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ 2, 3, 3, 2, 1 ] ],
>     [ [ 0, 0, 1, 0, 0 ],
>       [ 0, 4, 4, 0, 0 ],
>       [ 1, 2, 1, 0, 0 ],
>       [ 0, 0, 0, 0, 1 ],
>       [ 4, 4, 4, 4, 4 ] ] ]*Z(5)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,11)" in ri.possibleNearlySimple;
false
gap> ri.isNotPSL;
true

# PSL(2,11) 5b over GF(5)
# This group is over q=5 and not possible as
gap> grp := Group(
>   [
>     [ [ 0, 1, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ 3, 2, 1, 4, 1 ] ],
>     [ [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ 0, 4, 4, 0, 0 ],
>       [ 0, 0, 0, 0, 1 ],
>       [ 0, 0, 0, 4, 4 ] ] ]*Z(5)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,11)" in ri.possibleNearlySimple;
false
gap> ri.isNotPSL;
true

# PSL(2,11) 5a over GF(11)
# This group is over q=11 and not possible as
gap> grp := Group(
>   [
>     [ [ 0, 1, 0, 0, 0 ],
>       [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ Z(11)^4, Z(11)^9, Z(11)^4, Z(11)^9, 1 ] ],
>     [ [ 1, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0 ],
>       [ 0, Z(11)^5, Z(11)^5, 0, 0 ],
>       [ 0, 0, 0, 0, 1 ],
>       [ Z(11)^2, 0, 0, Z(11)^5, Z(11)^5 ] ] ]*Z(11)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> "PSL(2,11)" in ri.possibleNearlySimple;
false
gap> ri.isNotPSL;
true

# 2.PSL(2,11) 6 over GF(11)
# This group preserves a form
gap> grp := Group(   [
>     [ [ 0, 1, 0, 0, 0, 0 ],
>       [ Z(11)^5, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 1, 0, 0 ],
>       [ 0, 0, Z(11)^5, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 0, 1 ],
>       [ 0, 0, 0, 0, Z(11)^5, 0 ] ],
>     [ [ 0, Z(11)^5, 0, 0, 0, 0 ],
>       [ 0, 0, 1, 0, 0, 0 ],
>       [ Z(11)^5, 0, 0, 0, 0, 0 ],
>       [ 0, 0, 0, 0, 1, 0 ],
>       [ Z(11)^3, Z(11)^7, Z(11)^5, Z(11)^7, Z(11)^8, Z(11)^4 ],
>       [ Z(11)^9, Z(11)^2, Z(11)^3, Z(11)^7, Z(11)^5, Z(11)^3 ] ] ]*Z(11)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> ri.isNotPSL;
true

#
# PSL(2,7)  in dimension 3a over GF(2) -- this is just SL(3,2)
gap> grp := Group(
>  [
>     [ [ 1, 0, 0 ],
>       [ 0, 1, 0 ],
>       [ 1, 0, 1 ] ],
>     [ [ 0, 1, 0 ],
>       [ 0, 0, 1 ],
>       [ 1, 0, 0 ] ] ]*Z(2)^0);;
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
true

# PSL(2,7)  in dimension 3b over GF(2) -- this is just SL(3,2)
gap> grp := Group(   [
>     [ [ 1, 0, 0 ],
>       [ 0, 1, 0 ],
>       [ 0, 1, 1 ] ],
>     [ [ 0, 1, 0 ],
>       [ 0, 0, 1 ],
>       [ 1, 0, 0 ] ] ]*Z(2)^0);;
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
true

# PSL(2,7)  in dimension 3 over GF(7) is isomorphic to Omega_3(7)
gap> grp := Group(
>   [
>     [ [ 0, 1, 0 ],
>       [ 1, 0, 0 ],
>       [ 6, 6, 6 ] ],
>     [ [ 0, 0, 1 ],
>       [ 1, 5, 2 ],
>       [ 2, 4, 2 ] ] ]*Z(7)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> ri.isSLContained = true;
false
gap> ri.possibleNearlySimple;
[  ]
gap> ri.isOmegaContained;
true

# PSL(2,7)  in dimension 3a over GF(9)
# here p = 3 so the group does not have the required two ppds
gap> grp := Group(
>   [
>     [ [ 2, 0, 0 ],
>       [ 0, 0, 1 ],
>       [ 0, 1, 0 ] ],
>     [ [ 0, 1, 0 ],
>       [ 2, 2, 0 ],
>       [ Z(3^2)^2, Z(3^2)^5, 1 ] ] ]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> ri.isNotPSL;
true
gap> ri.isSLContained;
"unknown"

# PSL(2,7)  in dimension 3b over GF(9)
# here p = 3 so the group does not have the required two ppds
gap> grp := Group(
>   [
>     [ [ 2, 0, 0 ],
>       [ 0, 0, 1 ],
>       [ 0, 1, 0 ] ],
>     [ [ 0, 1, 0 ],
>       [ 2, 2, 0 ],
>       [ Z(3^2)^6, Z(3^2)^7, Z(3)^0 ] ] ]*Z(3)^0);;
gap> ri := RECOG.ClassicalNamingState(grp);;
gap> ri.isNotPSL;
true
gap> ri.isSLContained;
"unknown"

# Singer cycle normalizers in prime dimension should not be named as SL
gap> grp := ClassicalMaximals("L",7,3)[7];;
gap> Size(grp);
7651
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
"unknown"
gap> grp := ClassicalMaximals("L",7,5)[8];;
gap> Size(RecognizeGroup(grp));
136717
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
"unknown"

# ... nor in dimension 3 for q = 2 mod 3, where the order 3 Frobenius
# is a ppd(3,q;2)-element. Groups 7:3 < SL(3,2), 31:3 < SL(3,5) and
# 133:3 < SL(3,11) from ClassicalMaximalsGeneric("L",3,q).
gap> grp := Group(Z(2)^0*[
>   [[1,0,0],[0,0,1],[0,1,1]],
>   [[0,1,0],[0,0,1],[1,1,0]]]);;
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
"unknown"
gap> grp := Group(Z(5)^0*[
>   [[1,0,0],[4,4,2],[3,2,0]],
>   [[0,2,2],[4,4,2],[4,3,4]]]);;
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
"unknown"
gap> grp := Group(Z(11)^0*[
>   [[1,0,0],[6,9,10],[0,3,1]],
>   [[4,10,3],[6,9,10],[9,8,9]]]);;
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
"unknown"

# L2(7) < SL(3,11), from ClassicalMaximalsGeneric("L",3,11)
gap> grp := Group(Z(11)^0*[
>   [[3,4,6],[8,7,1],[8,8,0]],
>   [[0,0,10],[6,1,6],[10,7,10]]]);;
gap> ri := RecogniseClassical(grp);;
gap> ri.isSLContained;
"unknown"

# A7 < Omega^+(6,2) = A8, from ClassicalMaximalsGeneric("O+",6,2)
gap> grp := Group(Z(2)^0*[
>   [[0,0,0,1,0,1],[0,0,0,0,1,1],[1,1,1,1,1,0],
>    [0,0,0,1,0,0],[0,1,0,0,0,1],[1,1,0,1,1,1]],
>   [[1,1,1,0,1,1],[0,1,0,0,0,1],[1,0,0,0,1,0],
>    [1,0,1,1,1,1],[1,0,0,1,0,0],[1,0,0,1,1,0]]]);;
gap> ri := RecogniseClassical(grp);;
gap> ri.isOmegaContained;
"unknown"

# some maximal subgroups of the conformal group CGO^+(8,5)
gap> ri := RECOG.ClassicalNamingState(maxes_cgo_plus_8_5[1]);;
gap> ri.isNotPSL;
true
gap> ri.isSLContained;
"unknown"
gap> ri.isOmegaContained;
false
gap> ri.isSUContained;
false
gap> ri.isSpContained;
false

#
gap> ri := RECOG.ClassicalNamingState(maxes_cgo_plus_8_5[2]);;
gap> ri.isNotPSL;
true
gap> ri.isSLContained;
"unknown"
gap> ri.isOmegaContained;
false
gap> ri.isSUContained;
false
gap> ri.isSpContained;
false

#
gap> ri := RECOG.ClassicalNamingState(maxes_cgo_plus_8_5[3]);;
gap> ri.isNotPSL;
true
gap> ri.isSLContained;
"unknown"
gap> ri.isOmegaContained;
false
gap> ri.isSUContained;
false
gap> ri.isSpContained;
false

#
gap> ri := RECOG.ClassicalNamingState(maxes_cgo_plus_8_5[4]);;
gap> ri.isNotPSL;
true
gap> ri.isSLContained;
"unknown"
gap> ri.isOmegaContained;
false
gap> ri.isSUContained;
false
gap> ri.isSpContained;
false

# the conformal groups CGO^+(8,q), and Omega^+(8,q) with all scalars
gap> ForAll([3, 5], q -> RecogniseClassical(
>        ConformalOrthogonalPlusGroup(8, q)).isOmegaContained = true);
true
gap> ForAll([3, 5], q -> RecogniseClassical(ClosureGroup(Omega(+1, 8, q),
>        Z(q) * One(GL(8, q)))).isOmegaContained = true);
true

# without an extension field witness, isNotExt stays "unknown"
gap> ri := rec(hint := "orthogonalplus", d := 10, q := 3, E := [6], LE := [],
>              currentgcd := 2, ClassicalForms := [], isNotExt := "unknown");;
gap> CallRecogMethod(FindHomMethodsClassical.RuledOutExtField, ri)
>    = TemporaryFailure;
true
gap> ri.isNotExt;
"unknown"
gap> ri := rec(hint := "orthogonalplus", d := 12, q := 3, E := [6, 10],
>              LE := [], currentgcd := 2, ClassicalForms := [],
>              isNotExt := "unknown");;
gap> CallRecogMethod(FindHomMethodsClassical.RuledOutExtField, ri)
>    = TemporaryFailure;
true
gap> ri.isNotExt;
"unknown"

#
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> SetInfoLevel(InfoRecog, oldRecogInfoLevel);
