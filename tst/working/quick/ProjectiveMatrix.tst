#@local B, D, F, G, M, N, a, b, c, d, e, f, m, m2, m4, m8, s, x
gap> START_TEST("ProjectiveMatrix.tst");

# One block: matrices modulo scalars
gap> F := GF(7);;
gap> M := ImmutableMatrix(F, Z(7)^0 * [[1,2,0],[0,1,3],[4,0,1]]);;
gap> a := ProjectiveMatrix(M);
<projective [ [ Z(7)^0, Z(7)^2, 0*Z(7) ], [ 0*Z(7), Z(7)^0, Z(7) ], 
  [ Z(7)^4, 0*Z(7), Z(7)^0 ] ]>
gap> b := ProjectiveMatrix(Z(7)^2 * M);;
gap> a = b;
true
gap> IsOne(a / b);
true
gap> IsOne(a);
false
gap> IsOne(ProjectiveMatrix(Z(7)^3 * One(M)));
true
gap> [ Order(a), ProjectiveOrder(M)[1], Order(M) ];
[ 57, 57, 171 ]
gap> IsOne(a ^ Order(a)) and IsOne(a ^ -Order(a));
true
gap> ForAll(DivisorsInt(Order(a)), k -> IsOne(a ^ k) = (k = Order(a)));
true
gap> IsOne(a * a^-1) and IsOne(a^-1 * b);
true
gap> IsOne(One(a)) and One(a) = a^0;
true
gap> a = a^2;
false
gap> Length(Set([ a, b, a^2, b^2, a^3 ]));
3
gap> IsMutable(Matrix(a));
false
gap> IsEqualProjective(Matrix(b), M);
true
gap> BlockRanges(a);
[ [ 1 .. 3 ] ]

# A scalar from a larger field
gap> M := ImmutableMatrix(GF(4), Z(2)^0 * [[1,1],[0,1]]);;
gap> ProjectiveMatrix(Z(4) * M) = ProjectiveMatrix(M);
true
gap> Order(ProjectiveMatrix(Z(4) * M));
2

# Matrix objects that are no lists, here over GF(257), become list matrices,
# so that they combine with those from IdentityMat
gap> e := ProjectiveMatrix(IdentityMat(2, GF(257)));;
gap> f := ProjectiveMatrix(IdentityMatrix(GF(257), 2));;
gap> e = f and IsOne(e * f) and IsPlistRep(Matrix(f));
true
gap> ProjectiveMatrixByBlocks([ IdentityMatrix(GF(257), 2) ]) = e;
true

# Two blocks: block diagonal matrices modulo block scalars
gap> B := [ [ 1 .. 2 ], [ 3 .. 4 ] ];;
gap> M := ImmutableMatrix(F, Z(7)^0 * [[1,2,0,0],[3,1,0,0],[0,0,1,3],[0,0,2,1]]);;
gap> D := DiagonalMat(Z(7)^0 * [ 2, 2, 3, 3 ]);;
gap> c := ProjectiveMatrix(M, B);
<projective on blocks [ [ 1 .. 2 ], [ 3 .. 4 ] ] 
[ [ Z(7)^0, Z(7)^2, 0*Z(7), 0*Z(7) ], [ Z(7), Z(7)^0, 0*Z(7), 0*Z(7) ], 
  [ 0*Z(7), 0*Z(7), Z(7)^0, Z(7) ], [ 0*Z(7), 0*Z(7), Z(7)^2, Z(7)^0 ] ]>
gap> d := ProjectiveMatrix(D * M, B);;
gap> c = d and IsOne(c / d) and IsOne(ProjectiveMatrix(D, B));
true
gap> IsOne(ProjectiveMatrix(D));
false
gap> ProjectiveMatrix(D * M) = ProjectiveMatrix(M);
false
gap> Order(c) = Lcm(ProjectiveOrder(ExtractSubMatrix(M, B[1], B[1]))[1],
>                   ProjectiveOrder(ExtractSubMatrix(M, B[2], B[2]))[1]);
true
gap> ForAll(DivisorsInt(Order(c)), k -> IsOne(c ^ k) = (k = Order(c)));
true
gap> c * d = c^2 and (c < c^2) <> (c^2 < c);
true
gap> BlockRanges(c);
[ [ 1, 2 ], [ 3, 4 ] ]
gap> DiagonalBlocks(c) = List(B, b -> ExtractSubMatrix(M, b, b));
true
gap> Matrix(c) = M and not IsMutable(Matrix(c));
true
gap> ForAll([ c * d, c^-1, c^3, One(c) ], x -> not IsMutable(DiagonalBlocks(x))
>          and not ForAny(DiagonalBlocks(x), IsMutable));
true
gap> Display(c);
projective matrix on blocks [ [ 1 .. 2 ], [ 3 .. 4 ] ]:
 1 2 . .
 3 1 . .
 . . 1 3
 . . 2 1
gap> Print(a, "\n");
ProjectiveMatrix( [ [ Z(7)^0, Z(7)^2, 0*Z(7) ], [ 0*Z(7), Z(7)^0, Z(7) ], 
  [ Z(7)^4, 0*Z(7), Z(7)^0 ] ] )
gap> Print(c, "\n");
ProjectiveMatrix( [ [ Z(7)^0, Z(7)^2, 0*Z(7), 0*Z(7) ], 
  [ Z(7), Z(7)^0, 0*Z(7), 0*Z(7) ], [ 0*Z(7), 0*Z(7), Z(7)^0, Z(7) ], 
  [ 0*Z(7), 0*Z(7), Z(7)^2, Z(7)^0 ] ], [ [ 1 .. 2 ], [ 3 .. 4 ] ] )
gap> s := "";; PrintTo(OutputTextString(s, false), c);;
gap> EvalString(s) = c;
true

# The input stays mutable
gap> N := MutableCopyMatrix(D * M);;
gap> ProjectiveMatrix(N, B) = c and IsMutable(N[1]) and IsMutable(N[3]);
true

# Blocks given as plain lists become ranges
gap> ProjectiveMatrix(M, [ [ 1, 2 ], [ 3, 4 ] ]) = c;
true

# Normal forms
gap> NormalFormOfProjectiveMatrix(a) = NormalFormOfProjectiveMatrix(b);
true
gap> N := NormalFormOfProjectiveMatrix(d);;
gap> N = NormalFormOfProjectiveMatrix(c) and not IsMutable(N);
true
gap> List(B, r -> N[r[1], r[1]]);
[ Z(7)^0, Z(7)^0 ]
gap> N := Z(2)^0 * [ [ 1, 1 ], [ 0, 1 ] ];;
gap> NormalFormOfProjectiveMatrix(ProjectiveMatrix(Z(4) * N)) = N;
true

# Diagonal blocks
gap> DiagonalBlock(c, 2) = ExtractSubMatrix(M, B[2], B[2]);
true
gap> ProjectiveMatrixByBlocks(DiagonalBlocks(d)) = c;
true
gap> BlockRanges(ProjectiveMatrixByBlocks(DiagonalBlocks(c)));
[ [ 1, 2 ], [ 3, 4 ] ]
gap> ProjectiveMatrixByBlocks([ ]);
Error, <blocks> must be a non-empty list of matrices
gap> ProjectiveMatrixByBlocks([ Z(7)^0 * [ [ 1, 2 ] ] ]);
Error, <blocks> must be a list of non-empty square matrices
gap> ProjectiveMatrixByBlocks([ [ [ 1 ] ] ]);
Error, <blocks> must be defined over finite fields
gap> ProjectiveMatrixByBlocks([ [ [ Z(7) ] ], [ [ Z(5) ] ] ]);
Error, <blocks> must have one characteristic
gap> ProjectiveMatrixByBlocks([ Z(7)^0 * [ [ 1, 2 ], [ 2, 4 ] ] ]);
Error, <blocks> must be invertible

# Blocks stored over different fields
gap> m2 := ImmutableMatrix(GF(2), Z(2)^0 * [ [ 1, 1 ], [ 0, 1 ] ]);;
gap> m4 := ImmutableMatrix(GF(4), [ [ Z(4), 0*Z(2) ], [ 0*Z(2), Z(2)^0 ] ]);;
gap> m8 := ImmutableMatrix(GF(8), [ [ Z(8), 0*Z(2) ], [ 0*Z(2), Z(2)^0 ] ]);;
gap> List([ [ m2, m4 ], [ m4, m2 ], [ m2, m4, m8 ] ], function(l)
>      local x, n;
>      x := ProjectiveMatrixByBlocks(l);
>      n := NormalFormOfProjectiveMatrix(x);
>      return [ Matrix(x) = DirectSumMat(l), Size(BaseDomain(Matrix(x))),
>               ForAll(BlockRanges(x), r -> IsOne(n[r[1], r[1]])) ];
>    end);
[ [ true, 4, true ], [ true, 4, true ], [ true, 64, true ] ]

# Invalid input
gap> ProjectiveMatrix(5);
Error, <M> must be a matrix
gap> ProjectiveMatrix(Z(7)^0 * [[1,2],[2,4]]);
Error, <M> must be invertible
gap> ProjectiveMatrix([[1,2],[3,4]]);
Error, <M> must be defined over a finite field
gap> ProjectiveMatrix(Z(7)^0 * [[1,2,3]]);
Error, <M> must be a non-empty square matrix
gap> ProjectiveMatrix(M, [ [ 1 .. 3 ], [ 4 ] ]);
Error, <M> must be block diagonal with respect to <ranges>
gap> ProjectiveMatrix(M, [ [ 3, 4 ], [ 1, 2 ] ]);
Error, <ranges> must be a partition of [1..4] into ranges, in order
gap> ProjectiveMatrix(M, [ [ 1 .. 2 ] ]);
Error, <ranges> must be a partition of [1..4] into ranges, in order

# Mixing with matrices, vectors and other block ranges is an error
gap> N := ProjectiveMatrix(M);;
gap> IsIdenticalObj(FamilyObj(N), FamilyObj(c));
true
gap> N = c;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> N * c;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> c = M;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> M = c;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> c * M;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> M * c;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> M[1] * c;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> c < M;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> N < c;
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> x := ProjectiveMatrixByBlocks([ One(M){[1]}{[1]}, One(M){[1..3]}{[1..3]} ]);;
gap> x * ProjectiveMatrixByBlocks(Reversed(DiagonalBlocks(x)));
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> x = ProjectiveMatrixByBlocks(Reversed(DiagonalBlocks(x)));
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> x < ProjectiveMatrixByBlocks(Reversed(DiagonalBlocks(x)));
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges
gap> c = fail;
false
gap> a * ProjectiveMatrix(One(GF(5)) * [[1,1,0],[0,1,0],[0,0,1]]);
Error, a projective matrix combines only with projective matrices of its chara\
cteristic and block ranges

# Groups: generation works, enumeration is refused
gap> G := Group(a, b^2);
<group with 2 generators>
gap> IsProjectiveMatrixGroup(G);
true
gap> IsOne(One(G)) and One(G) = One(a);
true
gap> IsFinite(G) and IsFinite(Group(One(a)));
true
gap> Group(a, c);
Error, usage: Group(<gen>,...), Group(<gens>), Group(<gens>,<id>)
gap> List([ [ a, c ], [ c, c^2 ], GeneratorsWithMemory([ a, b ]), G ],
>         IsGeneratorsOfMagmaWithInverses);
[ false, true, true, false ]
gap> Size(G);
Error, refusing to enumerate a group of projective matrices; use recognition i\
nstead
gap> a in G;
Error, refusing to enumerate a group of projective matrices; use recognition i\
nstead
gap> AsList(G);
Error, refusing to enumerate a group of projective matrices; use recognition i\
nstead
gap> [ FieldOfProjectiveGroup(G), DegreeOfProjectiveGroup(G) ];
[ GF(7), 3 ]
gap> FieldOfProjectiveGroup(Group(ProjectiveMatrix(Z(49) * Matrix(a))));
GF(7^2)
gap> G := Group([ ], One(c));;
gap> [ FieldOfProjectiveGroup(G), DegreeOfProjectiveGroup(G) ];
[ GF(7), 4 ]

# Memory
gap> m := GeneratorsWithMemory([ a, b ]);;
gap> x := m[1] * m[2]^-1;;
gap> IsProjectiveMatrix(x) and IsOne(x) and x = One(a);
true
gap> Order(m[1]) = Order(a) and IsOne(m[1] ^ Order(a));
true
gap> ResultOfStraightLineProgram(SLPOfElm(x * m[1]), [ a, b ]) = a;
true
gap> BlockRanges(x);
[ [ 1 .. 3 ] ]
gap> DiagonalBlocks(x) = DiagonalBlocks(StripMemory(x));
true
gap> Matrix(x) = Matrix(StripMemory(x)) and
>    DiagonalBlock(x, 1) = DiagonalBlock(StripMemory(x), 1) and
>    NormalFormOfProjectiveMatrix(m[1]) = NormalFormOfProjectiveMatrix(b);
true

#
gap> STOP_TEST("ProjectiveMatrix.tst");
