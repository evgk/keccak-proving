// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Independent numeric verification of the Lean witness. The scalar
// permutation regenerates rotations and round constants. The transform
// processes the complemented cube as 15 + 11 axes, then eliminates binary
// rows by least set bit. Compile in C++20 mode with OpenMP.
#ifdef NDEBUG
#error "Keep runtime checks enabled"
#endif
#include <string>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
using namespace std;
using Word=uint64_t;
struct Value {
    Word x[25];
    void add(const Value& a){
        for(int i=0;i<25;i++)x[i]^=a.x[i];
    }
    bool operator==(const Value&)const=default;
};
struct RoundData {
    Word constant[24]={};
    int pos[24],angle[24];
    RoundData(){
        unsigned lfsr=1;
        int x=1,y=0;
        for(int t=0;t<24;t++){
            int z=y; y=(2*x+3*y)%5; x=z;
            pos[t]=x+5*y;
            angle[t]=((t+1)*(t+2)/2)%64;
            for(int j=0;j<7;j++){
                constant[t]^=Word(lfsr&1)<<((1<<j)-1);
                lfsr=((lfsr<<1)^((lfsr>>7)*0x71))&255;
            }
        }
        assert(constant[23]==0x8000000080008008ULL);
    }
    void compute(Value& out, Word a, Word b) const {
        out=Value{}; Word* s=out.x;
        s[0]=a; s[1]=b;
        for(int t=0;t<24;t++){
            Word c[5];
            for(int i=0;i<5;i++)c[i]=s[i]^s[i+5]^s[i+10]^s[i+15]^s[i+20];
            for(int i=0;i<5;i++){
                Word d=c[(i+4)%5]^rotl(c[(i+1)%5],1);
                for(int j=i;j<25;j+=5)s[j]^=d;
            }
            Word hold=s[1];
            for(int j=0;j<24;j++){
                auto tmp=s[pos[j]]; s[pos[j]]=rotl(hold,angle[j]);hold=tmp;
            }
            for(int k=0;k<25;k+=5){
                Word first=s[k],second=s[k+1];
                for(int i=0;i<3;i++)s[k+i]^=(~s[k+i+1])&s[k+i+2];
                s[k+3]^=(~s[k+4])&first;s[k+4]^=(~first)&second;
            }
            s[0]^=constant[t];
        }
    }
};
void up(Value* data,int count){
    for(int d=count/2;d;d/=2)
        for(int b=0;b<count;b+=d*2)for(int j=b;j<b+d;j++)data[j].add(data[j+d]);
}

// Independent path. For a support a, ANF[a] = XOR over z containing
// the omitted bits of a, after z is complemented in 26 bits.
int main(int argc,char** argv){
    if(argc!=3 || (string(argv[1])!="26" && string(argv[1])!="22")){
        fprintf(stderr, "Expected a dimension (22 or 26) and a witness file.\n");
        return 2;
    }
    const unsigned n=unsigned(atoi(argv[1]));
    const unsigned limit=1u<<n,all=limit-1,weight=n==26?23:18;
    const unsigned hi=1u<<(n-15),lo=1u<<15;
    static_assert(endian::native==endian::little);
    static_assert(sizeof(Value)==200&&sizeof(unsigned)==4);
    RoundData perm; Value zero;
    perm.compute(zero,0,0);
    assert(zero.x[0]==0xf1258f7940e1dde7ULL && zero.x[1]==0x84d5ccf933c0478aULL);
    vector<unsigned> low;
    for(unsigned i=0;i<lo;i++)if(unsigned(popcount(i))<=n-weight)low.push_back(i);
    vector<Value> rows(low.size()*hi);
    unsigned evaluated=0;
    const double start=omp_get_wtime();
    #pragma omp parallel reduction(+:evaluated)
    {
        vector<Value> work(lo);
        #pragma omp for
        for(unsigned i=0;i<hi;i++){
            for(unsigned j=0;j<lo;j++){
                unsigned x=all^(i*lo+j);
                perm.compute(work[j],x,2);
                ++evaluated;
            }
            up(work.data(),lo);
            for(size_t j=0;j<low.size();j++)rows[j*hi+i]=work[low[j]];
        }
        #pragma omp for
        for(size_t j=0;j<low.size();j++)up(&rows[j*hi],hi);
    }
    assert(evaluated==limit);
    FILE* f=fopen(argv[2],"rb");
    assert(f);
    vector<Value> basis(1600);
    unsigned r=0,previous=0;
    for(unsigned q=0;q<1600;++q){
        Value b;
        unsigned label;
        assert(fread(&label,4,1,f)==1 && label>previous && label<limit);
        assert(unsigned(popcount(label))>=weight);
        previous=label;
        const unsigned complement=all^label;
        const unsigned wanted=complement%lo;
        const auto it=lower_bound(low.begin(),low.end(),wanted);
        assert(it!=low.end() && *it==wanted);
        Value a=rows[(it-low.begin())*hi+complement/lo];
        assert(fread(&b,200,1,f)==1&&a==b);
        for(;;){
            unsigned p=0;
            while(p<25&&!a.x[p])++p;
            assert(p<25);
            unsigned k=p*64+countr_zero(a.x[p]);
            if(!basis[k].x[p]){basis[k]=a;++r;break;}
            a.add(basis[k]);
        }
    }
    assert(r==1600&&fgetc(f)==EOF&&!ferror(f));fclose(f);
    printf("Independent path. %u distinct labels, %u matching rows, rank %u, %.3fs\n",evaluated,r,r,omp_get_wtime()-start);
}
