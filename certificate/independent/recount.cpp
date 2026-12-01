#include <cstdint>
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>

unsigned mod_power(unsigned b, unsigned e, unsigned p) {
    unsigned a = 1;
    while (e) {
        if (e&1U) a = (uint64_t)a*b%p;
        b = (uint64_t)b*b%p;
        e >>= 1;
    }
    return a;
}

bool primitive_root_2(int r) {
    int m=r-1;
    for(int q=2;q*q<=m;++q) {
        if(m%q) continue;
        if(mod_power(2,(r-1)/q,r)==1) return false;
        while(m%q==0) m/=q;
    }
    return m==1 || mod_power(2,(r-1)/m,r)!=1;
}

mpz_class polynomial_gcd(mpz_class a,mpz_class b) {
    mpz_class shift;
    while(b!=0) {
        long diff=(long)mpz_sizeinbase(a.get_mpz_t(),2)-(long)mpz_sizeinbase(b.get_mpz_t(),2);
        if(diff<0) {std::swap(a,b); continue;}
        mpz_mul_2exp(shift.get_mpz_t(),b.get_mpz_t(),diff);
        mpz_xor(a.get_mpz_t(),a.get_mpz_t(),shift.get_mpz_t());
        if(a==0) return b;
    }
    return a;
}

int signature_rank_matrix(int r) {
    int n=(r-1)/2;
    std::vector<mpz_class> rows(n);
    int a=1;
    for(int i=0;i<n;++i) {
        int t=a;
        for(int j=0;j<n;++j) {
            // Sign of 2 cos(2pi t/r) under embedding j.
            if(4*t>r && 4*t<3*r) mpz_setbit(rows[i].get_mpz_t(),j);
            t=2*t%r;
        }
        a=2*a%r;
    }
    int rank=0;
    for(int j=0;j<n;++j) {
        int pivot=rank;
        while(pivot<n && !mpz_tstbit(rows[pivot].get_mpz_t(),j)) ++pivot;
        if(pivot==n) continue;
        std::swap(rows[rank],rows[pivot]);
        for(int i=rank+1;i<n;++i) if(mpz_tstbit(rows[i].get_mpz_t(),j)) rows[i]^=rows[rank];
        ++rank;
    }
    return rank;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "Usage: recount OUTPUT.tsv\n";
        return 2;
    }
    const int bound=100000;
    std::vector<bool> prime(bound+1,true);
    for(int p=2;p*p<=bound;++p) if(prime[p]) for(int i=p*p;i<=bound;i+=p) prime[i]=false;
    std::array<std::array<int,4>,8> counts{};
    std::ofstream table(argv[1]);
    if (!table) return 1;
    table<<"prime\tdegree_gcd\n";
    int parity_fail=0, matrix_count=0;
    for(int r=5;r<=bound;++r) {
        if(!prime[r]) continue;
        auto & c=counts[r%8];
        ++c[0];
        if(!primitive_root_2(r)) continue;
        ++c[1];
        int n=(r-1)/2, t=1;
        mpz_class s=0, m=1;
        mpz_setbit(m.get_mpz_t(),n);
        for(int i=0;i<n;++i) {
            if(4*t>r && 4*t<3*r) mpz_setbit(s.get_mpz_t(),i);
            t=2*t%r;
        }
        if(mpz_popcount(s.get_mpz_t())%2==0) ++parity_fail;
        mpz_class d=polynomial_gcd(m,s);
        int degree=mpz_sizeinbase(d.get_mpz_t(),2)-1;
        ++c[d==1?2:3];
        table<<r<<'\t'<<degree<<'\n';
        if (r<=150) std::cout<<r<<" degree "<<degree<<" gcd "<<d.get_str(16)<<" S=0x"<<s.get_str(16)<<"\n";
        if (r<=500) {assert(signature_rank_matrix(r)==n-degree); ++matrix_count;}
    }
    for(int i=0;i<8;++i) if(counts[i][0]) {
        std::cout<<"mod8="<<i;
        for(auto k:counts[i]) std::cout<<' '<<k;
        std::cout<<"\n";
    }
    std::cout<<"Even-popcount: "<<parity_fail<<", number of explicit rank checks: "<<matrix_count<<"\n";
}
