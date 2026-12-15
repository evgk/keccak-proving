// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Independent numeric verification of the Lean witness. The scalar
// permutation regenerates rotations and round constants. The transform
// processes the complemented cube as 15 + 10 axes, then eliminates binary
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
#include <map>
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
    void compute(Value& out) const {
        Word* s=out.x;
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
// Input offset followed by the 25 directions, with x + 5*y lane order.
// This table describes the input before any rounds.
const Value init[26]={
    {{0xcb756339fe769807ULL,0x57200b695065278fULL,0xa1762c33cbdb8c94ULL,0xa37d31203fa27dbbULL,0x4830e82b68e91acbULL,0x87d1cf2ac2768aabULL,0xec9cfa9fbc217868ULL,0x021c8c183098a566ULL,0x25e25b40854e2824ULL,0x984423b27a71a2efULL,0x3b1a2a66b0e7dadfULL,0x74184d155b6fd11bULL,0x4c9a53c1483125bdULL,0x6e0c05b5986cc785ULL,0x80a1046d86f5e2daULL,0x55728d06666b7119ULL,0x1418b3a4c2004df9ULL,0x73793a9925272eabULL,0x02ea7f8d24741ce2ULL,0x1868cd1cb1b4d35cULL,0xe6b02f40f4df36ceULL,0x30d999546cfc8614ULL,0xcd2f7918c26c3ed3ULL,0x8ad5fb5967e9acc0ULL,0x71a9d4ee2402b9a3ULL}},
    {{0x8f17bb134baf7133ULL,0xa4d5f8d795c4cd77ULL,0x15e321e26f34de00ULL,0xd89b3c9abf7809bbULL,0x46bc0abc6826ebdcULL,0x8f13bb134baf7133ULL,0xa4d5f8d795c4cd37ULL,0x15e321e26f35de02ULL,0x989b349abf7809bbULL,0xc6bc0abc6826ebdcULL,0x8f17bb134baf7123ULL,0xa4d5f8d795c4cd37ULL,0x15e321e26f34de00ULL,0x989b749abf7809bbULL,0xc6bc0abc6826ebdcULL,0x8f17bb134baf7133ULL,0xa4d5d8d791c4cd37ULL,0x15e321e26f34de00ULL,0x989b349abf7809bbULL,0x46bc0abc6826ebdcULL,0x8f17bb134baf7123ULL,0xa4d5f8d795c4cd37ULL,0x15e321e26f34de00ULL,0x989b349aff7809bbULL,0xc6bc0abc6826ebdcULL}},
    {{0x6bd6b389e4375d9aULL,0xf13f391c9a7b8a92ULL,0x4d74854aaf266fc4ULL,0x5e65c62b1aa6fabbULL,0x89c8a138d2c0409fULL,0x6bf6b389e6375d9aULL,0xf13f191c9a7b8a92ULL,0x4df4854aaf267fc4ULL,0x5e65862b1aaefabbULL,0x8988a138d2c040bfULL,0x6bf6b389e6375d1aULL,0xf13f391c9a7b8a92ULL,0x4df4c54aaf267bc4ULL,0x5e65862b1aa6fabbULL,0x89c8a130d2c0409fULL,0x6bf6b389e6375d9aULL,0xf13f291c9a7b8a92ULL,0x4df4854aaf267fc4ULL,0x5e65862b1aa6faabULL,0x89c8a138d2c0409fULL,0x6bf6b389e6375d9aULL,0xf13f391c9a7b8a92ULL,0x4df4854abf267fc4ULL,0x5e65862b1aa6fabbULL,0x89c8a1b8d2c0489fULL}},
    {{0xfb092611e027e5c1ULL,0x9905721f2012c894ULL,0xf3262e07600b962aULL,0x3501ae58200cff5bULL,0xc303e22fa00334d8ULL,0xf1092411e007e5c1ULL,0x9d05721f20126894ULL,0xf3062e07600b96aaULL,0x3501ae58200cff5bULL,0xc303e22fe00334d8ULL,0xf1092611e027e5c1ULL,0x9d05721f2012c89cULL,0xf3262e07600a962aULL,0x3511ae5c200cff5bULL,0xc303e22fe00334d8ULL,0xf1092611e027e5c1ULL,0x9d05721f2012c894ULL,0xb3262a07600b962aULL,0x3501ae08200cff5bULL,0xc303e22fe00334f8ULL,0xf1092411e027e5c1ULL,0x9d05721f2012c894ULL,0xf3262e07600b962aULL,0x3501ae58200cff5bULL,0xc303c22fe00334d8ULL}},
    {{0xfbc4d6189ab58f81ULL,0x4135e306bc246a6eULL,0x5d78908f1340e2f7ULL,0xae26b9a4d6b2444dULL,0x79af1595e2f95b4dULL,0xfbc4d6189aa18f81ULL,0x4135e346bc246a6eULL,0x5d78988f1340f2f7ULL,0xae26b9a4d6b2444dULL,0x79af1595e2f95b4dULL,0xfbc4d6189ab18f81ULL,0x4135e386bc246a6eULL,0x5d78908f1340e2f7ULL,0xae26b9a4d7b2444dULL,0x79af1595e2f95b4dULL,0xfbc4d6189ab18f81ULL,0x4135e306bc246a6eULL,0x5d78928f1340e2f7ULL,0x8e26b9a4d6b2444dULL,0x79af1595e2f95b4dULL,0xfbc4d6189ab18f80ULL,0x4135e306bc246a6eULL,0x5d78908f1340e2f7ULL,0xae26b9a4d6b2444cULL,0x79af1195e2f95b5dULL}},
    {{0x0280015e492d13f6ULL,0x078001899044d7b2ULL,0x0280006bedb1e026ULL,0x088000f13ef89b4aULL,0x0580024da8a4bcb6ULL,0x0280015e492d13f2ULL,0x03800189904cd7b2ULL,0x0280006bedb1e136ULL,0x098004f13ef89b4aULL,0x0580024da8a4bcb6ULL,0x0280015e492f13faULL,0x07800189904cd7b2ULL,0x0280006bedb1e136ULL,0x018004f13ef89b4aULL,0x0580024d28a4bcb6ULL,0x0280015e4b2d13f2ULL,0x07800189904cd7b2ULL,0x0280006bedb1e136ULL,0x098004f13efa9b4aULL,0x0580024de8a4bcb6ULL,0x0280015e492d13f2ULL,0x07800189904cd7a2ULL,0x0280006bedb1e336ULL,0x098004f13ef89b4aULL,0x0580024da9a4bcb6ULL}},
    {{0x0d0bba7af4dde07eULL,0x9f0c2a1c4b009f69ULL,0xc9014a735feebfebULL,0xaf2690b79a771251ULL,0x3313e44262ccd2adULL,0x0d0aba7af4cde07eULL,0x9f082b1c4b009f49ULL,0xc9010a335feebfebULL,0xab0690b79a771251ULL,0x3113e44263ccd2adULL,0x0d0bba7af4cde07eULL,0x9f082a1c4b009b69ULL,0xc90108735feebfabULL,0xaf2690b79a771251ULL,0x3113e44263ccd6adULL,0x0d0bba7af4cde07eULL,0x9f082a1c4b009f69ULL,0xc9010a735feebfcbULL,0x2f2690b79a771251ULL,0x3113ec4263ccd2adULL,0x0d0bba7af4cde07eULL,0x9f082a1c4b009f69ULL,0xc9010a735feebfebULL,0xaf2690b78a771251ULL,0x3113e44263ccd2edULL}},
    {{0xafbde2c4e3f9c588ULL,0x1a009a3799a6e88dULL,0xd3debc79b5a99782ULL,0xe4e711261647bf87ULL,0x9f9cd6afd1b434d2ULL,0xadbde2c4e3f9c588ULL,0x1a009a3789a6e88dULL,0xd3debc79b5299682ULL,0xe4e711261647bfa7ULL,0x9b9cd6afd1b41496ULL,0xafbde2c4e3f9c588ULL,0x1a009a378926e88dULL,0xd3debc79b5a99782ULL,0xe4e711261647bfa7ULL,0x9f9cd6afd1b43496ULL,0xafbde2c4e3f9c588ULL,0x1a109a3589a6e88dULL,0xd3debc79b5ad9782ULL,0xe4e711261647bfa7ULL,0x9f9cd6afd1b434d6ULL,0xbfbde2c4e3f9c588ULL,0x1a009a3789a6e88dULL,0xd3debc79b5ab9782ULL,0xe4e713261647bfa7ULL,0x9f9cd6afd1b43496ULL}},
    {{0xb90262fd824c46d6ULL,0x153af44c815eb63fULL,0xd69c4b798189f874ULL,0xf1f35f9a806bad25ULL,0x93f79a6184f12aa8ULL,0xb90262f8824d46d6ULL,0x157af44e815eb63fULL,0xd69c4b798189f874ULL,0xf1f35f9a806bad25ULL,0x93f79a6184f12a88ULL,0xb90262f8824c46d6ULL,0x153af44e815eb63fULL,0xd61c4b798189f874ULL,0xf1f35f9a806baf25ULL,0x93f79a6184f12a88ULL,0xb90262f8824c46d6ULL,0x153af44e815eb63fULL,0xd69c4b598189f874ULL,0xf1f35f9a806ba525ULL,0x93f78a6180f12a88ULL,0xb90262f8824c46d6ULL,0x153af44e815eb63fULL,0xd69c4b798189f874ULL,0xe1f35f9a806bad25ULL,0x93f79a6184f12a88ULL}},
    {{0x0875bcde7356e94bULL,0xeb38fde6f78a042bULL,0x70e6a098024e6638ULL,0xcdee2ebf7ae3b109ULL,0xdc0447139c4ee39eULL,0x08f5bcd67356ebcbULL,0xeb38fde6f78a052bULL,0x70e6a098026e6630ULL,0xcdee2ebf7ae3b109ULL,0xdc0457139c4ee39fULL,0x0875bcde7356ebcbULL,0xeb38fde6f788052bULL,0x70e6a098424e6638ULL,0xcdef2ebf7ae3b109ULL,0xdc0457139c4ee39fULL,0x0875bcde7356ebcbULL,0xeb38fde6f78a052bULL,0x71e6a098024e7638ULL,0xcdee2ebf7ae3b109ULL,0xdc0457139c46e39dULL,0x0875bcde7356ebcbULL,0xeb38fde6f78a052bULL,0x70e6a098024e6638ULL,0xcdee2ebf7ae33109ULL,0xde0457139c4ee39fULL}},
    {{0xd91162215d79b6bfULL,0xaa6d1afdb3fbc2f4ULL,0x88be3c6f77417aa5ULL,0x93289259025d5c08ULL,0xa54b561bb8ae3357ULL,0xd91162a15d79b6bfULL,0xaa6d1afd33fbc2f4ULL,0x88be3e6f77417aa5ULL,0x93299259025d5c28ULL,0xa5cb571bb8ae3357ULL,0xdb1162a15d79b7bfULL,0xaa6d1afdb3fbc2f4ULL,0x98be3e6e77417aa5ULL,0x93289259025d5c08ULL,0xa54b561bb88e3356ULL,0x991162a15d79b6bfULL,0xaa6d1afdf3fbc2f4ULL,0x88be3e6f77417aa5ULL,0x93689259025d5c08ULL,0xa54b561bb8ae3357ULL,0xd91162a15d79b6bfULL,0xae6d1addb3fbc2f4ULL,0x88be3e6f77413aa5ULL,0x93289259025d5c08ULL,0x854b561bbaae3357ULL}},
    {{0xb02fd80f009126e8ULL,0x0d44c824deb0af75ULL,0x9ab79815e710c4c6ULL,0xcbf9a8989cf034dbULL,0xaba61806bdf0780aULL,0xb02f880f109126e8ULL,0x8d44e824deb0af71ULL,0x9eb79815e710c4c6ULL,0xcbf9a8989cf034dbULL,0xaba61806bdf2780aULL,0xb02f880f009126e8ULL,0x8d44e824deb0af75ULL,0x9ab79815e710c4ceULL,0xcbf9a8189cd034dbULL,0xaba61806bdf2780aULL,0xb02f880f009126e8ULL,0x8d44e824deb0af75ULL,0x9ab59815e710c4c6ULL,0xcbf9a8989cf034dbULL,0xaaa61846bdf2780aULL,0xb02f880f009126e8ULL,0x8d44e824deb0af75ULL,0x9ab79815e710c4c6ULL,0xcbf9a8989cf035dbULL,0xaba61806bdf2780aULL}},
    {{0x6af89997717c4e00ULL,0x1ea6bd20cd534e00ULL,0x3e2f125fde178200ULL,0x9144d3fe09a26600ULL,0x55b5e0d0eb5af200ULL,0x6af89b97717c6e00ULL,0x1ea6bd22cd534e00ULL,0x3e2f1a5fde178201ULL,0x9144d3fa09a26600ULL,0x57b5e0d0eb5af200ULL,0x62f89b97717c6a00ULL,0x1ea6bd20cd534e00ULL,0x3e2f1a5bde178201ULL,0x9144d3fa09a26600ULL,0x55b5e0d0ebdaf200ULL,0x6af89b97717c6e00ULL,0x1ea6bd21cd534e00ULL,0x3e2f1a5fde178201ULL,0x9044d3fa09a26600ULL,0x55b5e0d0eb5af200ULL,0x6af89b97717c6e00ULL,0x1ea6bda0cd534e00ULL,0x3e2f1a5fde178201ULL,0x9144d3fa09a26600ULL,0x55b5e0d0eb5af200ULL}},
    {{0x89a2bc278f135b75ULL,0x6bc317afa4d78b04ULL,0xf130d5c415e26a28ULL,0x4d69e335989af2d2ULL,0x5e2c9b7ac6bc4c7dULL,0x89aabc278f135b75ULL,0x6bc317afa4d78b84ULL,0xf110d5c415e26e28ULL,0x4d69e335989af2d2ULL,0x5e2c9b7ac6bc4c7dULL,0x89aabc278f135b55ULL,0x6bc317afa4d78b04ULL,0xf110d5c415e26e28ULL,0x4d69e335989af2d2ULL,0x5e2c9b78c6bc4c7dULL,0x89aabc278f135f75ULL,0x6bc313afa4d78b04ULL,0xf110d5c415e26e28ULL,0x4d69e335d89af2d6ULL,0x5e2c9b7ac6bc4c7dULL,0x89aabc278f135b75ULL,0x6bc317afa4d78b04ULL,0xf110d5c415e26e28ULL,0x4d69e335989af2d2ULL,0x5e2c9b7ac6bc4c7dULL}},
    {{0xc000245f85c697d2ULL,0xc000153a688f220aULL,0x40001832d6a4dacdULL,0xc00004845f157c63ULL,0x40004e3b5498d3c7ULL,0xc000244f85c697d2ULL,0xc080153a688f2208ULL,0x40001832f6a4dacdULL,0xc00004c45f157d63ULL,0x40000e3b5498d3c7ULL,0x4000244f85c697d2ULL,0xc000153a688f2208ULL,0x40001832d6a4dacdULL,0xc00006c45f157d63ULL,0x40004e3b5498d3c7ULL,0xc000244f85c697d2ULL,0xc080153a688f2208ULL,0x40001832d6a4dacdULL,0xc00004c45f15fd63ULL,0x40004e3b5498d3c7ULL,0xc000244f85c697d2ULL,0xc000153a688f2208ULL,0x400018b2d6a4daedULL,0xc00004c45f157d63ULL,0x40004e3b54d8d3c7ULL}},
    {{0x69a9bcdd4e293303ULL,0x8bc53dee39857b26ULL,0xd1360099bb962512ULL,0x2d718ebb8111af0aULL,0x7e23e7011d43cd0cULL,0x69a9bcdd6e293301ULL,0x8bc53dee39a57b26ULL,0xd12600993b962512ULL,0x2d718e9b8151af0aULL,0x7e23c7011d43cd0cULL,0x29a93cdd6e293301ULL,0x8bc53dee39857b26ULL,0xd12600993bd62512ULL,0x2d718e9b8151af0aULL,0x7e23e7011d43c50cULL,0x69a9bcdd6e293101ULL,0x8bc53dee39957b06ULL,0xd12600993b962512ULL,0x2d719e9b8151af0aULL,0x7e23e7011d43cd0cULL,0x69a9bcdd6e293301ULL,0x8bc53dee39857b26ULL,0xd12600993b962512ULL,0x2d718e9b8151af0aULL,0x7e23e7011d43cd0cULL}},
    {{0xabce19a71b1056abULL,0xb139863cc0d762c6ULL,0x8d7bcf4de9e31a34ULL,0x1e01e4b09c9e3c79ULL,0x49bd15febabe9126ULL,0xabce19a71b1056afULL,0xb139863cc0d662c6ULL,0x8d7bcf4de9eb1a34ULL,0x1e0164b09c9e3c79ULL,0x49bd15febabe9126ULL,0xabce19a71b1056abULL,0xb139863cd0d662c6ULL,0x8d7bcf4de9eb1a34ULL,0x1e01e4b09c9e3c79ULL,0xc9bd15febabe9126ULL,0xabce18a71b1056abULL,0xb139863cc0d662c6ULL,0x8d7bcf4de9eb1a34ULL,0x1e01e4b09c9e3c79ULL,0x49bd15febabe9326ULL,0xabce19a7131056abULL,0xb139862cc0d662c6ULL,0x8d7bcf4de9eb1a34ULL,0x1e21a4b09c9e3c79ULL,0x49bd15febabe9126ULL}},
    {{0x9f9b8f5e8a5ebcc9ULL,0xca6113896957122bULL,0x22fd6e6bf18cd731ULL,0x344e3ef3406de20dULL,0x0b79a04c58f09a9eULL,0x9f9bcf5e8a5ebcc9ULL,0xda6113896957122bULL,0xa2fd6e6bf18cd731ULL,0x344e3ef3486de20dULL,0x0b79a04c58f09a9eULL,0x9f9b8f5e8a5ebcc9ULL,0xda6113896957132bULL,0xa2fd6e6bf18cd731ULL,0x344e3ef3406de20dULL,0x0b79a84c58f09a9eULL,0x9f9b8f5e8a4ebcc9ULL,0xda6113896957122bULL,0xa2fd6e6bf18cd731ULL,0x344e3ef3406de20dULL,0x0b59a04c58f09a9eULL,0x9f9b8f5e8a5ebc49ULL,0xda6113896957122bULL,0xa2fd6e6bf18cd731ULL,0x344e3ef1446de20dULL,0x0b79a04c58f09a9eULL}},
    {{0xe204e5e135c70cd3ULL,0x98f5f57d789c830eULL,0xbd38d8ce26ad47ecULL,0x12e686f9af90d271ULL,0xd7ef0f1bc41ecbdeULL,0xe604e5e135870cd3ULL,0x98f5f57d789cc30eULL,0xbd38f8ce27ad47ecULL,0x12e686f9af905271ULL,0xd7ef0f1bc49ecbdeULL,0xe684e4e135870cd3ULL,0x98f5f57d789c830eULL,0xbd38f8ce27adc7ecULL,0x12e686f9af905271ULL,0xd7ef0f1bc41ecbceULL,0xe604c5e135870cd7ULL,0x98f5f57d789ca30eULL,0xbd38f8ce27ad47ecULL,0x12e686d9af905271ULL,0xd7ef0f1bc41ecbdeULL,0xe604e5e135870cd3ULL,0x98f5f57d788c830eULL,0xbd38b8ce27ad47ecULL,0x12e686f9af905271ULL,0xd7ef0f1bc41ecadeULL}},
    {{0x99faaf7d724063ccULL,0xbca6c4ee2ac00922ULL,0x122635d9ac403573ULL,0xd340789be3c09620ULL,0xe0b5262127c051a9ULL,0x99faaf7d724063ccULL,0xbda6c4ee2ac00922ULL,0x1a2e35d9ac413573ULL,0xd340789be3409620ULL,0xe0b5262127c051a9ULL,0x99faaf7d724063ccULL,0xbda6c4ee2ac00932ULL,0x1a2635d9ac413573ULL,0xd340789be3c09620ULL,0xe0b526a127c051a9ULL,0x99faaf5d724063ccULL,0xbda6c4ee2ac00922ULL,0x1a2635d9ac413573ULL,0xd340789be3c09620ULL,0xe0b7262127c051a9ULL,0x99faaf7d724063c4ULL,0xbda6c4ee2ac01922ULL,0x1a2635d9ac413573ULL,0xd340789bc3c09620ULL,0xe0b5262127c051a9ULL}},
    {{0x4f549f9344d66b34ULL,0x4385c957b5c6f379ULL,0xee68ab62f8884c26ULL,0x56d6b31a26bf5fafULL,0xc85f0c3c2f1b89c6ULL,0x4f549e9344d66f34ULL,0x4385c957b5c6f379ULL,0xee68af62f8884c26ULL,0x56d6b31a26bf5fafULL,0xc85f8c3c2f1b89c6ULL,0x4f549e9344d66f34ULL,0x4385c957b5c6f378ULL,0xce68af6278884c26ULL,0x56d6b31a26bf5fafULL,0xc85f8c3c2f1b89c4ULL,0xcf549e9344d66f34ULL,0x4385c957b5c6f379ULL,0xe668af62f8884c26ULL,0x56f6b31a26b75fafULL,0xc85f8c3c2f1b89c6ULL,0x4f549e9344d66f34ULL,0x4385c957b5e6f379ULL,0xee68af62f8884c26ULL,0x56d6b31aa6bf5fafULL,0xc85f8c3c2f1b89c6ULL}},
    {{0xe26bef78975b34d1ULL,0x9af1b826bb8b7824ULL,0xbc4d3baf1668267aULL,0x135e05c4c6f3af6bULL,0xd7899f35e845c688ULL,0xe26bef789f5b34d1ULL,0x9af13826bb8b7824ULL,0xbc4d3baf3668267aULL,0x135e05c4c6e3af6bULL,0xd7899f35e845c688ULL,0xe26bcf789f5b34d1ULL,0x9af1b826bb8b7824ULL,0xbc4d3baf3668267aULL,0x135e05c4c6e3af6bULL,0xd7899f35e845c488ULL,0xe26bef789f5b34d1ULL,0x9af1b826bb8f782cULL,0xbc4d3baf3668267aULL,0x135e01c4c6e3af2bULL,0xd7899f35e845c688ULL,0xe26bef789f5b34d1ULL,0x9af1b826bb8b7824ULL,0xbc4d3baf3668267aULL,0x135e05c4c6e3af6bULL,0xd7899f35e845c688ULL}},
    {{0x12526bdf5c9aed02ULL,0xd64af13b8abc4b05ULL,0xe22c4d766b135302ULL,0x9f235e26f8d7ad01ULL,0xbe87898849e27701ULL,0x12526bdf5c9aed02ULL,0xd60af13b8abc4b05ULL,0xe02c4d766b131302ULL,0x9f235e26f8d7ad01ULL,0xbf87898849e27701ULL,0x12526bdf5c9aed02ULL,0xd60af13b8abc4901ULL,0xe02c4d766b131302ULL,0x9b235e26f8d7ad01ULL,0xbf8789a849e27701ULL,0x12526bd75c9aed02ULL,0xd60af13b8abc4b05ULL,0xe02c4d766b131302ULL,0x9f235e26f8d7ad01ULL,0xbf87898849e27f01ULL,0x12526bdf5c9aed00ULL,0xd62af13b8abc4b05ULL,0xe02c4d766b131302ULL,0x9f235e26f0d7ad01ULL,0xbf87898849e27701ULL}},
    {{0x71375e26a84bc6f4ULL,0xcd7b89af1e9136bbULL,0x5e266bc4cb6d786fULL,0x09a6f135e9be2f6aULL,0xebc04d78b969ab82ULL,0x71375e26a84bc674ULL,0x4d7b89af1c9136abULL,0xde266bc4cb6d786fULL,0x09a6f135e9be2f6aULL,0xebc04d78b969ab82ULL,0x71375e26a84bc6f4ULL,0xcd7b89af1a9136abULL,0x5e266bc4cb6d786fULL,0x09a6f135e9be276aULL,0xebc04d78b969ab82ULL,0x71375e26a84bc6f4ULL,0xcd7b89af1e9136abULL,0x5e266bc4db6d786fULL,0x09a6f135e9fe2f6aULL,0xebc04d78b969ab82ULL,0x71375e26a84bc6f4ULL,0xcd7b89af1e9136abULL,0x5e266bc4cb6d786fULL,0x09aef135e9be2f6aULL,0xebc04d789969ab82ULL}},
    {{0x13b88fcef5e2fe31ULL,0x6e66a489389ae80dULL,0x3e6f14e1e6bc0b1eULL,0xa0049838ef115149ULL,0x8f75c6ad84d4ad2bULL,0x13b88fcef5e3fe31ULL,0x6e66a499389ae90dULL,0x3e6f14e1e6b80b1eULL,0xa004d838ef115149ULL,0x8f75c6ac84d6ad2bULL,0x13b88fcaf5e3fe31ULL,0x6e66a489389ae80dULL,0x3e6f14e1e6b80b1eULL,0xa0049838ef115149ULL,0xcf75c6ad84d4ad2bULL,0x13b88f4ef5e3fe31ULL,0x6e66a489389ae88dULL,0x3e6f14e1e6b80b1eULL,0xa80498386f115149ULL,0x8f75c6ad84d4ad2bULL,0x13b88fcef5e3fe31ULL,0x6e66a481389aa80dULL,0x3eef15e1e6b80b1eULL,0xa0049838ef115149ULL,0x8f75c6ed84d4ad2bULL}},
    {{0xef15811c6c2fa5adULL,0x04d41d48f2452f50ULL,0xf5e16e2a4fb5457eULL,0x389ab93156fab167ULL,0xe6b5fb898ca7fa0cULL,0xef15811c692fa5adULL,0x04d41d48f2442f50ULL,0xf5e16e2a5fb54d7eULL,0x389ab93156fab167ULL,0xe6b5bb898ca7fa0cULL,0xef15811c682fa5adULL,0x84d41d48f2452f50ULL,0xf5e1ee2a5fb54d7eULL,0x389ab93156fab167ULL,0xe6bdbb8d8ca7fa0cULL,0xef17811c682fa5adULL,0x04d41d48f2452f50ULL,0xf5e14e2a5fb54d7eULL,0x389ab9b156fab147ULL,0xe6b5bb898ca7fa0cULL,0xef15811c682fa5adULL,0x04d41d48f2452fd0ULL,0xf5e16e2a5fb54d7eULL,0x389ab93156f8b177ULL,0xe6b5fb898ca7fa0cULL}},
};
void up(Value* data,int count){
    for(int d=count/2;d;d/=2)
        for(int b=0;b<count;b+=d*2)for(int j=b;j<b+d;j++)data[j].add(data[j+d]);
}

// Independent path. For a support a, ANF[a] = XOR over z containing
// the omitted bits of a, after z is complemented in 25 bits.
int main(int argc,char** argv){
    if(argc!=2){
        fprintf(stderr, "Expected the dumped witness file.\n");
        return 2;
    }
    constexpr unsigned n=25, weight=21;
    const unsigned limit=1u<<n,all=limit-1;
    const unsigned hi=1u<<(n-15),lo=1u<<15;
    static_assert(endian::native==endian::little);
    static_assert(sizeof(Value)==200&&sizeof(unsigned)==4);
    RoundData perm; Value zero{};
    perm.compute(zero);
    assert(zero.x[0]==0xf1258f7940e1dde7ULL && zero.x[1]==0x84d5ccf933c0478aULL);
    vector<unsigned> low;
    for(unsigned i=0;i<lo;i++){
        unsigned b=i&8191;
        if (popcount(i)<=4 && (popcount(b)<=1 || b==6144 || b==4352))
            low.push_back(i);
    }
    vector<Value> rows(low.size()*hi);
    vector<Value> initialLow(lo), initialHigh(hi);
    {
        for(unsigned j=0;j<lo;j++){
            initialLow[j]=init[0];
            for(unsigned k=0;k<15;k++)if(j>>k&1)initialLow[j].add(init[k+1]);
        }
        for(unsigned i=0;i<hi;i++){
            for(unsigned k=0;k<n-15;k++)if(i>>k&1)initialHigh[i].add(init[k+16]);
        }
    }
    unsigned evaluated=0;
    const double start=omp_get_wtime();
    #pragma omp parallel reduction(+:evaluated)
    {
        vector<Value> work(lo);
        #pragma omp for
        for(unsigned i=0;i<hi;i++){
            if(i<hi/32)continue;
            for(unsigned j=0;j<lo;j++){
                unsigned x=all^(i*lo+j);
                work[j]=initialLow[x%lo];
                work[j].add(initialHigh[x/lo]);
                perm.compute(work[j]);
                ++evaluated;
            }
            up(work.data(),lo);
            for(size_t j=0;j<low.size();j++)rows[j*hi+i]=work[low[j]];
        }
        #pragma omp for
        for(size_t j=0;j<low.size();j++)up(&rows[j*hi],hi);
    }
    assert(evaluated==limit*31/32);
    FILE* f=fopen(argv[1],"rb");
    assert(f);
    map<unsigned,Value> byOmission;
    unsigned previous=0;
    for(unsigned q=0;q<3040;++q){
        Value b;
        unsigned label;
        assert(fread(&label,4,1,f)==1 && label>previous && label<limit*31/32);
        assert(unsigned(popcount(label))>=weight);
        previous=label;
        const unsigned complement=all^label;
        const unsigned wanted=complement%lo;
        const auto it=lower_bound(low.begin(),low.end(),wanted);
        assert(it!=low.end() && *it==wanted);
        const Value& a=rows[(it-low.begin())*hi+complement/lo];
        assert(fread(&b,200,1,f)==1 && a==b);
        byOmission.emplace(complement,a);
    }
    assert(fgetc(f)==EOF && !ferror(f));
    fclose(f);
    struct Basis {
        vector<Value> pivots=vector<Value>(1600);
        unsigned rank=0;
        void insert(Value a){
            for(;;){
                unsigned p=0;
                while(p<25 && !a.x[p])++p;
                if (p==25) return;
                unsigned k=p*64+countr_zero(a.x[p]);
                if(!pivots[k].x[p]){pivots[k]=a;++rank;return;}
                a.add(pivots[k]);
            }
        }
    };
    Basis common;
    vector<unsigned> triples;
    unsigned observed=0, virtuals=0;
    for(auto& [omitted,value]:byOmission){
        if(popcount(omitted)<=3) { common.insert(value);++observed; }
        else for(unsigned k=20;k<25;k++){
            const unsigned bit=1u<<k;
            if(omitted&bit)triples.push_back(omitted^bit);
        }
    }
    sort(triples.begin(),triples.end());
    triples.erase(unique(triples.begin(),triples.end()),triples.end());
    for(auto t:triples) if(!(t>>20)) ++virtuals;
    fprintf(stderr,"observed %u rank %u triples %zu virtuals %u\n",observed,common.rank,triples.size(),virtuals);
    assert(observed==895 && common.rank>=880 && triples.size()==940 && virtuals==160);
    for(unsigned mask=1;mask<32;mask++){
        Basis basis=common;
        for(unsigned t:triples){
            Value product{};
            for(unsigned i=0;i<5;i++){
                const unsigned bit=1u<<(20+i);
                if(((mask>>i)&1) && !(t&bit)){
                    // Drop Y_S since its pairing with the proposed scalar vanishes by degree.
                    product.add(byOmission.at(t|bit));
                }
            }
            basis.insert(product);
        }
        assert(basis.rank==1600);
    }
    printf("All %u inputs, 3040 matching rows, common rank %u, all 31 product tests rank 1600, %.3fs\n",
           evaluated,common.rank,omp_get_wtime()-start);
}
