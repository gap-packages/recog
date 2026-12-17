This file describes changes in the recog package.

## Unreleased

- Add projective matrices, experimental: `ProjectiveMatrix(M)` stands for
  the matrix `M` modulo scalars, or modulo one scalar per diagonal block,
  and its `IsOne`, `=` and `Order` ignore these scalars. Recognition does
  not use them yet (issue #82, PR #690)

## 1.6.0 (2026-12-09)

Requirements and interface:

- Require GAP 4.16, AtlasRep 2.1.11, Forms 1.3.0 and genss 1.6.9, the
  versions bundled with GAP 4.16.0, and orb 5.1.0. Drop the compatibility
  code for older GAP versions and for matgrp 0.70-0.72 (PRs #552, #628)
- Rename the Info classes other than `InfoRecog` to start with
  `InfoRecog_`, so that tab completion on `InfoRecog` finds them; e.g.
  `InfoClassical` is now `InfoRecog_ClassicalNaming`. The old names still
  work (PR #538)
- Add `InfoRecog_ClassicalNatural` to follow the constructive recognition
  of SL(d,q) in its natural representation separately from the rest of
  recog (PR #537)
- `RandomSubproduct` now returns the identity only if all its entries are
  trivial, and takes an optional record setting the random source and
  the identity test. It replaces `RECOG.RandomSubproduct` (PRs #539, #550)
- A leaf method must now set the size of its node; recog raises an error
  naming the method instead of computing the size of the group (PR #640)
- Remove the unused method `FindHomMethodsMatrix.NaturalSL` (PR #663)
- `RecogniseClassical` now returns a record with a fixed, documented set
  of components instead of its working record, and the new component
  `type` names the classical group it found. `DisplayRecog`, which
  printed a selection of the working record, is removed

New capabilities and speed-ups:

- `SnAnUnknownDegree` implements the extensions by Conder and Holt and
  now recognises An and Sn of degree n >= 7 in any representation,
  instead of n >= 11 (PRs #265, #512)
- Name the classical groups in dimension 2: `RecogniseClassical` left
  `isSLContained` at "unknown" for every 2-dimensional group.
  `ClassicalNatural` now uses it in every dimension (issue #345,
  PRs #551, #579, #584)
- Recognise matrix groups whose matrices are stored over a larger field
  than their entries generate, such as the subfield subgroups returned by
  the ClassicalMaximals package (PR #585)
- Name Omega+(8,q) for q = 3, 5 by an invariant 4-form instead of a
  stabiliser chain (PR #564)
- Add the attribute `LeafData`, in which each leaf method records the
  isomorphism type and composition factors it found, and the function
  `CompositionFactorsOfRecogNode`. `DisplayCompositionFactors` now uses
  them and works for projective groups (issue #62, PR #589)
- Use the black-box recognition of SL(d,q) in defining characteristic
  too, so that non-natural representations such as the exterior square
  of SL(5,q) no longer fall back to a stabiliser chain. It now also
  works for PSL(3,q) with q = 25 and q = 121 (PRs #671, #674)

Bug fixes:

- Fixed many bugs in naming classical groups with `RecogniseClassical`
  and made it more reliable: it returned "unknown" for SL(d,q) with large
  q, named some proper subgroups as the full classical group, misread
  groups containing scalars, missed rare witnesses in dimension 4, and did
  not record the quadratic form of Omega+(d,q) and Omega-(d,q) for q odd
  (issue #492, PRs #368, #496, #497, #544, #545, #562, #571, #600, #604,
  #605, #606, #607, #611, #617, #620, #621, #624, #627, #632, #680)
- Fixed many errors raised during recognition, e.g. "no 1st choice method
  found for `+`" over fields with more than 256 elements, failures of
  `TensorDecomposable` whenever it applied, and "Orbit too long" in
  `StabilizerChainProj`, and "hash function not applicable" in
  `SLPforElement` for an element stored unlike the generators of its group
  (PRs #552, #580, #581, #582, #587, #588, #591, #595, #596, #598)
- Fixed recognition trees with a wrong `Size`, missing kernel elements or
  wrong nice generators, among them the C3 and BlockScalar kernels, the
  lower left p-group kernel of projective groups, BlocksModScalars nodes
  and the PSL leaves (issue #503, PRs #505, #519, #557, #570, #573, #576,
  #590, #594, #597)
- Fixed rare failures and wrong orders in the recognition of projective
  groups, caused by scalars from a larger field in the `Subfield` method,
  by trivial generators slowing the mixing of random elements, and by
  socle generators misleading the test for the characteristic (PRs #666,
  #669, #670)
- Fixed the C6 method, which failed on some extraspecial normalisers and
  could then fall back to a stabiliser chain on 10^7 points (PRs #555,
  #583)
- Fixed `FindElmOfEvenNormalSubgroup` discarding some involutions it
  found, and failing on the trivial group (PR #539)
- Fixed the constructive recognition of SL(d,q) choosing blocks that
  split over GF(q) (PRs #516, #622)

Testing and documentation:

- `RECOG.TestGroup` checks the nice generators of every node and tries
  elements outside the group (PRs #428, #575)
- Add a chapter on what recog can and cannot do, define the group of a
  recognition node, cite the literature the manual uses, and credit all
  contributors (PRs #635, #636, #638, #676)
- Complete the chapter on writing recognition methods, and many
  corrections to the manual and method descriptions (PRs #548, #601, #602,
  #613, #614, #616, #677, #678)

## 1.5.1 (2026-05-19)

- Add a small workaround for compatibility with the matgrp package

## 1.5.0 (2026-05-19)

- Add a first `StdPresentation` implementation (needs further tuning)
- Implement verification via a new property `IsCorrect`
- Countless bug fixes and other improvements, too many to list individually

## 1.4.4 (2025-01-22)

- Fix an unexpected error during recognition when trying to split
  group as direct products (in `RECOG.DirectFactorsFinder`)
- Fix an unexpected error in `RECOG.SmallHomomorphicImageProjectiveGroup`
- Fix an unexpected error in the C6 recognition code (a call to
  `ConvertToMatrixRep` was missing)
- Remove left-over debug message which sometimes printed "With 2" or
  similar messages during recognition

## 1.4.3 (2024-10-16)

- Stop overriding the system library function `MTX.InvariantBilinearForm`
  with an old version (this was meant to fix a bug in GAP but has been
  unnecessary for a couple years, and now impedes improvements for this
  function in GAP)
- Various internal and janitorial changes

## 1.4.2 (2022-09-27)

- Fix more compatibility issues with matgrp <= 0.70
- Rename `order` to `OrderFunc` to avoid clashes with existing code
- Speed up default test suite

## 1.4.1 (2022-09-26)

- Fix compatibility with matgrp <= 0.70

## 1.4.0 (2022-09-26)

- A huge number of changes (over 388 commits since the previous release)
  were made, with many bug fixes and improvements, but also renamed APIs
  and more. Unfortunately this may break some code using recog. If this
  happens to, you, please let us know about it via our issue tracker
  <https://github.com/gap-packages/recog/issues> or by sending and email
  to Max Horn <mhorn@rptu.de>.

## 1.3.2 (2019-04-15)

- Many janitorial changes

## 1.3.1 (2018-09-18)

- Fix some test cases
- Disable more dead code
- More minor changes

## 1.3 (2018-09-16)

- Requires GAP >= 4.9
- Merge the recogbase package into recog
- Remove tons of unused code & files
- Add many comments throughout the codebase (e.g. notes on the origin
  of some algorithms; FIXME and TODO remarks; ...)
- Fix many bugs in the recognition code leading to errors or incorrect recognitions
- Replace involution finder for SL_2 in even characteristic (faster & less buggy)
- Add more tests
- Set up continuous integration using Travis CI, to ensure new code changes
  are immediately tested for regressions
- Introduce self-explanatory names for recognition method results
  (true -> Success, false -> NeverApplicable, fail -> TemporaryFailure,
  NotApplicable -> NotEnoughInformation); this revealed various bugs where
  the wrong values were returned
- Refactor CallMethods, to make it easier to understand and work on
- Improve the documentation; in particular, the tables of recognition methods
  with their rankings are now generated from the code, and thus are always
  up-to-date (previously, they were from that)
- Add Randomize methods for non-compressed vectors to support fields with more than 256 elements (fixes issue #15)
- Many other small changes, cleanups, etc.

## 1.2.5 (2016-03-08)

- Maintenance release

## 1.2.4 (2016-01-07)

- Fix bugs with handling of scalars in projective matrix groups (see issues #2 and #4)
- Fix misdetection of SL(2,q), odd q (see issue #3)
- Fix bug leading to "Error: Group() called with empty list of generators" (see issue #5)
- Workaround for problem with L2(31) (see issue #6)
- Fix endless loop when recognizing GL(2,q) with q <= 32 (see issue #9)
- Detect if DoHintedLowIndex runs into an infinite loop
- Add various source code comments
- Move FindKernelLowerLeftPGroup from recogbase to recog
- Move website to https://gap-packages.github.io/recog/
- Update documentation
- Splits some large source files into multiple
- Remove lots of unused code and files
- Remove GAP 4.4 compatibility code

## 1.2.3 (2014-09-24)

- Update Max Neunhöffer's contact data
- Use AutoDoc to generate title page of the manual from PackageInfo.g
- Remove Ákos' contact data
- Add Max Horn as a maintainer

## 1.2.2 (2014-04-04)

- Previous release had an invalid release date in
  PackageInfo.g (2014-04-31 instead of 2014-03-31).
- Merge HISTORY and CHANGES files.

## 1.2.1 (2014-03-31)

- Move package repository and website to GitHub

## 1.2 (2012-05-28)

- ???

## 1.1 (2011-07-29)

- Fixed some bugs in nonconstructive classical natural recognition.
- Added method for known stabilizer chain.
- Adapt to forms package.
- Fixed global namespace pollution.
- Fixed too lazy generation of kernel.
- New SL_n natural rep method.
- Note IsSimpleGroup and IsAlmostSimpleGroup whenever known.
- Guarantee that StabilizerChain leaf method has a faithful
  action on the first orbit.

## 1.0 (2009-11-05)

- Initial release
