// Exhaustive finite checks for the rational cyclic seed argument.
// Build and run: g++ -std=c++17 -O3 check_orbit.cpp -o check_orbit && ./check_orbit
// No external packages. Every subspace is over the base field. An empty
// subspace can be dropped from simultaneous tests and is not enumerated.
// All checks stay enabled under -DNDEBUG.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using Count = uint64_t;
static void check(bool b, const char *msg) {
    if (!b) throw runtime_error(msg);
}
static int power(int q, int n) {
    int z = 1;
    while (n--) z *= q;
    return z;
}

// Fields 2, 3, 4 and 5.  In F4 the two bits are coefficients of 1 and
// a with a^2+a+1=0. Vectors are base-q integers, coordinate 0 first.
struct Field {
    int q, n, size, plus[5][5], times[5][5], neg[5];
    vector<array<int,8>> digits;
    vector<vector<int>> dot, sum, mult;
    Field(int q, int n): q(q), n(n), size(power(q,n)), digits(size),
        dot(size,vector<int>(size)), sum(dot), mult(q,vector<int>(size)) {
        check(q>=2 && q<=5 && 0<n && n<=8 && size<=256, "unsupported parameters");
        for (int a=0;a<q;a++) {
            neg[a] = (q==4 ? a : (q-a)%q);
            for (int b=0;b<q;b++) {
                plus[a][b] = (q==4 ? a^b : (a+b)%q);
                if (q!=4) times[a][b] = a*b%q;
                else {
                    int c = ((b&1)?a:0) ^ ((b&2)?a<<1:0);
                    times[a][b] = (c&4)?c^7:c;
                }
            }
        }
        for (int x=0;x<size;x++) {
            int y=x;
            for (int i=0;i<n;i++,y/=q) digits[x][i] = y%q;
        }
        for (int x=0;x<size;x++) for (int y=0;y<size;y++) {
            for (int i=n-1;i>=0;i--) {
                int a=digits[x][i], b=digits[y][i];
                dot[x][y]=plus[dot[x][y]][times[a][b]];
                sum[x][y]=q*sum[x][y]+plus[a][b];
                if (x<q) mult[x][y]=q*mult[x][y]+times[x][b];
            }
        }
    }
};

struct Space { int k; vector<int> lines; };
static vector<Space> enumerate(const Field& F) {
    // Enumerate RREF bases. Representatives of projective lines are
    // normalized by fixing their first nonzero basis coefficient to one.
    int n=F.n, q=F.q;
    vector<Space> result;
    for (int mask=1;mask<(1<<n);mask++) {
        vector<int> basis;
        vector<pair<int,int>> freeCells;
        for (int i=0;i<n;i++) if (mask>>i&1) {
            for (int j=i+1;j<n;j++) if (!(mask>>j&1))
                freeCells.emplace_back(basis.size(), power(q,j));
            basis.push_back(power(q,i));
        }
        int k=int(basis.size());
        for (int r=0;r<power(q,freeCells.size());r++) {
            auto rows=basis;
            int u=r;
            for (auto [i,p]: freeCells) { rows[i] += (u%q)*p; u/=q; }
            Space W{k,{}};
            W.lines.reserve((power(q,k)-1)/(q-1));
            for (int i=0;i<k;i++) for (int a=0;a<power(q,k-1-i);a++) {
                int x=rows[i];
                for (int j=i+1;j<k;j++)
                    x=F.sum[x][F.mult[F.digits[a][j-1-i]][rows[j]]];
                W.lines.push_back(x);
            }
            result.push_back(move(W));
        }
    }
    // Independently compare dimension counts with the Gaussian recurrence.
    vector<int> count(n+1,0); count[0]=1;
    for (int i=1;i<=n;i++) for (int k=i;k>=1;k--)
        count[k]+=power(q,i-k)*count[k-1];
    for (auto& W: result) count[W.k]--;
    for (int i=1;i<=n;i++) check(count[i]==0,"wrong number of subspaces");
    return result;
}
struct Bits {
    array<Count,4> a{};
    void set(int i) { a[i/64]|=Count(1)<<(i%64); }
    void unite(const Bits& b) { for (int i=0;i<4;i++) a[i]|=b.a[i]; }
    Bits operator-(const Bits& b) const {
        Bits c; for (int i=0;i<4;i++) c.a[i]=a[i]&~b.a[i]; return c;
    }
    Bits operator&(const Bits& b) const {
        Bits c; for (int i=0;i<4;i++) c.a[i]=a[i]&b.a[i]; return c;
    }
    int count() const {
        int z=0; for (Count x:a) z+=__builtin_popcountll(x); return z;
    }
};

// Polynomials over F in increasing coefficient order.
using Poly = vector<int>;
static void trim(Poly& a) { while (!a.empty() && !a.back()) a.pop_back(); }
static Poly gcd_poly(const Field& F,Poly a,Poly b) {
    trim(a); trim(b);
    while (!b.empty()) {
        int inverse=1;
        while (F.times[inverse][b.back()]!=1) ++inverse;
        while (a.size()>=b.size()) {
            int c=F.neg[F.times[inverse][a.back()]];
            for (size_t i=0;i<b.size();i++) {
                auto& term=a[a.size()-b.size()+i];
                term=F.plus[term][F.times[b[i]][c]];
            }
            trim(a);
        }
        a.swap(b);
    }
    return a;
}
static int rational_roots(const Field& F,const Poly& a) {
    int roots=0;
    for (int u=0;u<F.q;u++) {
        int val=0;
        for (int i=int(a.size())-1;i>=0;i--) val=F.plus[F.times[u][val]][a[i]];
        roots+=val==0;
    }
    return roots;
}

// For monic g(T) of degree n, Z is multiplication by T modulo g.
// The eigenvector at a root y is g(T)/(T-y). Compute s applied to this
// polynomial by synthetic division, as a polynomial in y. Its gcd with
// g tests all eigenlines. Its gcd with gcd(g,g') tests repeated factors.
static Poly pairing(const Field& F,int s,const Poly& g) {
    Poly h(F.n);
    for (int i=0;i<F.n;i++) for (int j=i+1;j<=F.n;j++)
        h[j-1-i]=F.plus[h[j-1-i]][F.times[F.digits[s][i]][g[j]]];
    return h;
}

// Enumerate unordered tuples of spaces allowing repetitions and record
// whether SOME tuple has no preserving seed in each of three classes.
struct Endpoint {
    Bits forced,cyclic;
    bool missAny=false,missForced=false,missCyclic=false;
    Count families=0;
    void walk(const vector<Bits>& masks,int len,size_t limit,const Bits& current) {
        for (size_t i=0;i<limit;i++) {
            auto next=current&masks[i];
            if (len==1) {
                families++;
                missAny |= next.a==array<Count,4>{};
                missForced |= (next&forced).a==array<Count,4>{};
                missCyclic |= (next&cyclic).a==array<Count,4>{};
            } else walk(masks,len-1,i+1,next);
        }
    }
};
struct Totals {
    Count poly=0, single=0, pair=0, triple=0, unrestrictedMiss=0,
          cyclicMiss=0, forcedMiss=0, obstructed=0, eligible=0, cyclicSeeds=0;
    Count endPoly=0, endFamilies=0, endMissAny=0, endMissCyclic=0;
    void add(const Totals& z) {
        poly+=z.poly; single+=z.single; pair+=z.pair; triple+=z.triple;
        unrestrictedMiss+=z.unrestrictedMiss; cyclicMiss+=z.cyclicMiss;
        forcedMiss+=z.forcedMiss; obstructed+=z.obstructed; eligible+=z.eligible;
        cyclicSeeds+=z.cyclicSeeds;
        endPoly+=z.endPoly; endFamilies+=z.endFamilies;
        endMissAny+=z.endMissAny; endMissCyclic+=z.endMissCyclic;
    }
};
static Totals run(int q,int n) {
    Field F(q,n);
    auto spaces=enumerate(F);
    int N=F.size;
    Bits all;
    for (int s=0;s<N;s++) all.set(s);
    Totals out;
    for (int g=0;g<N;g++) { // lower coefficients of the monic polynomial
        out.poly++;
        // Indices of seeds killing each vector for the first k iterates.
        vector<vector<Bits>> kill(n+1, vector<Bits>(N));
        for (int s=0;s<N;s++) {
            int row=s;
            for (int v=1;v<N;v++) if (F.dot[row][v]==0) kill[1][v].set(s);
            for (int k=2;k<=n;k++) {
                row=row/q+F.neg[F.dot[row][g]]*(N/q);
                for (int v=1;v<N;v++) if (!F.dot[row][v]) kill[k][v].set(s);
            }
        }
        // Intersect zero conditions across the entire prefix.
        for (int k=2;k<=n;k++) for (int v=1;v<N;v++)
            kill[k][v]=kill[k][v]&kill[k-1][v];
        Bits cyclic=all;
        for (int v=1;v<N;v++) cyclic=cyclic-kill[n][v];
        int nc=cyclic.count();
        check(nc>0,"no cyclic seed");
        out.cyclicSeeds+=nc;
        Poly G(F.digits[g].begin(),F.digits[g].begin()+n), deriv(n);
        G.push_back(1);
        for (int i=1;i<=n;i++) for (int r=0;r<i;r++) deriv[i-1]=F.plus[deriv[i-1]][G[i]];
        Poly repeated=gcd_poly(F,G,deriv);
        bool obstruction=rational_roots(F,repeated)>=2, twoRoots=rational_roots(F,G)>=2;
        out.obstructed+=obstruction;
        Bits forced,alternate;
        for (int s=0;s<N;s++) {
            auto h=pairing(F,s,G);
            if (gcd_poly(F,h,repeated).size()==1) forced.set(s);
            if (gcd_poly(F,h,G).size()==1) alternate.set(s);
        }
        check(cyclic.a==alternate.a,"cyclic mask mismatch");
        bool endpoint=(q==3 && n<=4) || (q==4 && n<=3) || q==5;
        vector<Bits> good,unrestricted;
        bool lacksAny=false, lacksCyclic=false;
        for (const Space& W: spaces) {
            Bits bad;
            for (int v: W.lines) bad.unite(kill[W.k][v]);
            Bits ok=cyclic-bad;
            out.single++;
            if ((all-bad).count()==0) { out.unrestrictedMiss++; lacksAny=true; }
            if (!ok.count()) { out.cyclicMiss++; lacksCyclic=true; }
            if (q==2) {
                out.eligible+=!obstruction;
                if ((forced-bad).count()==0) {
                    out.forcedMiss++;
                    check(obstruction,"binary repeated-factor criterion failed");
                }
            } else {
                // Lower bound for the fraction of cyclic seeds preserving W.
                check(ok.count()*power(q-1,W.k)>=nc*power(q-2,W.k),"single bound");
                good.push_back(ok);
                if (endpoint) unrestricted.push_back(all-bad);
            }
        }
        if (q==2) {
            check(lacksAny==obstruction,"wrong binary obstruction");
            check(lacksCyclic==twoRoots,"wrong binary cyclic obstruction");
        }
        if (endpoint) {
            Endpoint e{forced,cyclic};
            e.walk(unrestricted,q-1,unrestricted.size(),all);
            check(e.missAny==obstruction,"endpoint unrestricted obstruction");
            check(e.missForced==obstruction,"endpoint forced obstruction");
            check(e.missCyclic==twoRoots,"endpoint cyclic obstruction");
            out.endPoly++;
            out.endFamilies+=e.families;
            out.endMissAny+=e.missAny; out.endMissCyclic+=e.missCyclic;
        }
        // Unordered families with repetitions. For dimension list k_j,
        // test count*(q-1)^max(k_j) >= nc * product_l(q-1 - #{k_j>=l}).
        if (q>=4) for (size_t i=0;i<good.size();i++)
            for (size_t j=0;j<=i;j++) {
                int u=spaces[i].k, v=spaces[j].k;
                if (u>v) swap(u,v);
                Bits both=good[i]&good[j];
                check(both.count()*power(q-1,v)>=nc*power(q-3,u)*power(q-2,v-u),
                      "pair bound");
                out.pair++;
                if (q==5) for (size_t h=0;h<=j;h++) {
                    int a=min(u,spaces[h].k), c=max(v,spaces[h].k);
                    int b=u+v+spaces[h].k-a-c;
                    check((both&good[h]).count()*power(q-1,c)>=
                          nc*power(q-4,a)*power(q-3,b-a)*power(q-2,c-b),
                          "triple bound");
                    out.triple++;
                }
            }
    }
    cout<<"q="<<q<<" n="<<n<<" monic="<<out.poly<<" nonzero_spaces="<<spaces.size()
        <<" singles="<<out.single;
    if (q==2) cout<<" obstructed_polys="<<out.obstructed<<" no_seed="<<out.unrestrictedMiss
                  <<" no_forced_seed="<<out.forcedMiss<<" no_cyclic_seed="<<out.cyclicMiss;
    if (q>=4) cout<<" pairs="<<out.pair;
    if (q==5) cout<<" triples="<<out.triple;
    if (out.endPoly) cout<<" endpoint_families="<<out.endFamilies
        <<" bad_polys_any="<<out.endMissAny<<" bad_polys_cyclic="<<out.endMissCyclic;
    cout<<endl;
    return out;
}
int main() {
    cout<<"All monic companions, all nonzero rational subspaces. Counts of families include the polynomial.\n"
        <<"Binary obstruction means T^2(T+1)^2 divides the polynomial. Forced seeds are nonzero on every repeated eigenline.\n"
        <<"A binary miss is counted per (polynomial,space). For q >= 3 we test the cyclic fraction bound for families of size <= q-2.\n"
        <<"Endpoint families (q>=3): size q-1. Bad polynomial counts mean at least one family lacks a common seed of the indicated class.\n";
    Totals binary, other;
    for (int n=1;n<=8;n++) binary.add(run(2,n));
    for (int n=1;n<=5;n++) other.add(run(3,n));
    for (int n=1;n<=4;n++) other.add(run(4,n));
    for (int n=1;n<=3;n++) other.add(run(5,n));
    cout<<"Binary totals: monic="<<binary.poly<<" singles="<<binary.single
        <<" obstructed_polys="<<binary.obstructed<<" eligible_for_forcing="<<binary.eligible
        <<" no_seed="<<binary.unrestrictedMiss<<" no_forced_seed="<<binary.forcedMiss
        <<" no_cyclic_seed="<<binary.cyclicMiss<<'\n';
    cout<<"q >= 3 totals: monic="<<other.poly<<" singles="<<other.single
        <<" pairs="<<other.pair<<" triples="<<other.triple<<'\n';
    cout<<"Endpoint totals (q >= 3): monic="<<other.endPoly<<" families="<<other.endFamilies
        <<" bad_polys_any="<<other.endMissAny<<" bad_polys_cyclic="<<other.endMissCyclic<<'\n';
    cout<<"PASS: binary and simultaneous classifications and all stated lower bounds.\n";
}
