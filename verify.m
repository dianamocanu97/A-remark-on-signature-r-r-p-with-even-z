//The following Magma code belongs to the proof of Corollary 1.5. It checks the assumptions of Theorem 1.4 for all primes 5<=r<=100000. 

UpperBound := 100000;
MatrixCheckThrough := 1000;
F2 := GF(2);
P<X> := PolynomialRing(F2);

function SignaturePolynomial2(r, P)
    n := (r-1) div 2;
    F := BaseRing(P);
    coeffs := [ F!0 : j in [1..n] ];
    v := 1;
    for j in [1..n] do
        w := (2*v) mod r;
        a := (v gt n) select 1 else 0;
        b := (w gt n) select 1 else 0;
        coeffs[j] := F!(a+b);
        v := w;
    end for;
    assert v eq r-1;
    S := P!coeffs;
    assert Evaluate(S, F!1) eq F!1;
    return S;
end function;

Good := [];
PrimeCount := 0;
CongruenceCount := 0;
PrimitiveCount := 0;
EvenNarrowCount := 0;

for r in [5..UpperBound] do
    if not IsPrime(r) then continue; end if;
    PrimeCount +:= 1;
    if not (r mod 8 in {3,5}) then continue; end if;
    CongruenceCount +:= 1;
    if Order(GF(r)!2) ne r-1 then continue; end if;
    PrimitiveCount +:= 1;

    n := (r-1) div 2;
    S := SignaturePolynomial2(r, P);
    delta := Degree(GCD(S, X^n-1));

    if r le MatrixCheckThrough then
        M := Matrix(F2, n, n,
            [ ((a*b mod r) le n) select F2!1 else F2!0
              : a,b in [1..n] ]);
        assert Rank(M) eq n-delta;
    end if;

    if delta eq 0 then
        Append(~Good, r);
    else
        EvenNarrowCount +:= 1;
    end if;
end for;

assert #Good + EvenNarrowCount eq PrimitiveCount;
Expected := [
    [149,15], [500,30], [1000,51], [2000,98],
    [5000,215], [10000,412], [20000,736],
    [30000,1066], [50000,1682], [100000,3160]
];
for row in Expected do
    if row[1] le UpperBound then
        assert #[r : r in Good | r le row[1]] eq row[2];
    end if;
end for;

if UpperBound ge 149 then
    assert [r : r in Good | r le 149] eq
        [5,11,13,19,37,53,59,61,67,83,101,107,131,139,149];
end if;
if UpperBound eq 100000 then
    assert [PrimeCount, CongruenceCount, PrimitiveCount,
            EvenNarrowCount, #Good]
           eq [9590,4807,3602,442,3160];
end if;

print "Counts: primes, congruence, primitive, even, good";
print [PrimeCount, CongruenceCount, PrimitiveCount,
       EvenNarrowCount, #Good];
print "The complete set R:";
print Good;
