"""Independent finite check of the new generator/edge/shift identities.
Not a Lean proof, and not a replacement for the general proof.
"""
from math import isqrt

def prime(r):
    return r >= 2 and all(r % d for d in range(2, isqrt(r)+1))

def rank(rows):
    basis = {}
    for x in rows:
        while x:
            d = x.bit_length()-1
            if d in basis: x ^= basis[d]
            else:
                basis[d] = x
                break
    return len(basis)

def gcd(a,b):
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b=b,a
    return a

count=even=odd=0
for r in range(5,501):
    if not prime(r): continue
    if len({pow(2,k,r) for k in range(r-1)}) != r-1: continue
    n=(r-1)//2
    t=lambda j: int(pow(2,j,r)>n)
    s=lambda j: t(j+1)^t(j)
    assert all(t(j+n)==(t(j)^1) and s(j+n)==s(j) for j in range(2*n))
    prefixes=[sum((t(j+k)^t(j))<<j for j in range(n)) for k in range(n+1)]
    edges=[sum(s(j+k)<<j for j in range(n)) for k in range(n)]
    assert prefixes[0]==0 and prefixes[-1]==(1<<n)-1
    assert all(prefixes[k]^prefixes[k+1]==edges[k] for k in range(n))
    S=edges[0]
    assert all(edges[k]==((S>>k)|(S<<(n-k)))&((1<<n)-1) for k in range(n))
    # Actual usual generator signs are signs of sin(2*pi*a*2^j/r)/sin(2*pi*2^j/r),
    # computed by exact residue tests; no floating point or trigonometry evaluation.
    generators=[sum((int(a*pow(2,j,r)%r>n)^t(j))<<j for j in range(n)) for a in range(1,r)]
    rankS=rank(edges)
    assert rank(prefixes)==rankS==rank(generators)==rank(prefixes+generators)
    assert rankS==n-(gcd(S,(1<<n)|1).bit_length()-1)
    count+=1; even+=n%2==0; odd+=n%2==1
print(f"Verified generator spans, endpoint/complement, prefix differences, cyclic shifts and gcd ranks for {count} primes r<=500 with primitive 2.")
print(f"Even n: {even}; odd n: {odd}.")
