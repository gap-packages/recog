# Agent instructions for recog

## Factorisation

Never call `Factors` on a polynomial without its ring: write
`Factors(PolynomialRing(F), pol)` with the field the code means, usually
`GF(q)`. A bare `Factors(pol)` factors over the field of the coefficients,
which can be a proper subfield, and then gives the wrong factor degrees.

Factor integers with `FactorsInt(n)`, so that every `Factors` call is a
polynomial one.
