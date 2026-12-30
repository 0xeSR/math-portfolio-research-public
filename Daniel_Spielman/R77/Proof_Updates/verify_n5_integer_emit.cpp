// Independent integer-directed fixed-point replay of recovered R77 n=5 checker.
// Grid 2^-40; all proof-bearing arithmetic uses signed int64 endpoints and __int128 intermediates.
// Floating conversions at the print boundary ONLY.
#include <cstdint>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cassert>
#include <omp.h>
#include <string>
using W=__int128_t;
constexpr int64_t SCALE = 1LL << 40;
W fld(W a,W b){assert(b>0); W q=a/b,r=a%b; return q-(r<0);}
W cld(W a,W b){assert(b>0); W q=a/b,r=a%b; return q+(r>0);}
struct Q {
  int64_t z;
  Q():z(0){}
  Q(long long a){W t=W(a)*SCALE;assert(t>=INT64_MIN&&t<=INT64_MAX);z=t;}
  static Q raw(W a){assert(a>=INT64_MIN&&a<=INT64_MAX);Q r;r.z=a;return r;}
  static Q decimal(const char* p){
    W num=0,den=1;bool frac=false;
    for(;*p;p++){if(*p=='.'){frac=true;continue;} assert(*p>='0'&&*p<='9');num=num*10+(*p-'0');if(frac)den*=10;}
    return raw(cld(num*SCALE,den));
  }
  explicit operator int()const{assert(z/SCALE>=INT_MIN&&z/SCALE<=INT_MAX);return z/SCALE;}
  double display() const {return double(z)/SCALE;}
};
bool operator<(Q a,Q b){return a.z<b.z;} bool operator<=(Q a,Q b){return a.z<=b.z;}
bool operator>(Q a,Q b){return a.z>b.z;} bool operator>=(Q a,Q b){return a.z>=b.z;}
bool operator==(Q a,Q b){return a.z==b.z;} bool operator!=(Q a,Q b){return a.z!=b.z;}
Q operator-(Q a){return Q::raw(-W(a.z));}
Q add_up(Q a,Q b){return Q::raw(W(a.z)+b.z);} Q add_dn(Q a,Q b){return add_up(a,b);}
Q sub_up(Q a,Q b){return Q::raw(W(a.z)-b.z);} Q sub_dn(Q a,Q b){return sub_up(a,b);}
Q mul_up(Q a,Q b){return Q::raw(cld(W(a.z)*b.z,SCALE));} Q mul_dn(Q a,Q b){return Q::raw(fld(W(a.z)*b.z,SCALE));}
Q div_up(Q a,Q b){assert(b.z>0);return Q::raw(cld(W(a.z)*SCALE,b.z));}
Q div_dn(Q a,Q b){assert(b.z>0);return Q::raw(fld(W(a.z)*SCALE,b.z));}
Q operator+(Q a,Q b){return add_up(a,b);} Q operator-(Q a,Q b){return sub_up(a,b);}
Q operator*(Q a,Q b){return mul_up(a,b);} Q operator/(Q a,Q b){return div_up(a,b);}
Q qabs(Q a){return a.z>=0?a:-a;}
Q qceil(Q a){return Q::raw(cld(a.z,SCALE)*SCALE);}
Q sqrt_up(Q a){
  if(a.z<=0)return Q(0);
  W n=W(a.z)*SCALE;
  int bits=0;for(W v=n;v;v>>=1)bits++;
  W x=W(1)<<((bits+1)/2);
  while(true){W y=(x+n/x)/2;if(y>=x)break;x=y;}
  assert(x*x<=n && (x+1)*(x+1)>n);
  return Q::raw(x+(x*x<n));
}
inline Q pow_dn_pos(Q a, int k) {
    if (k == 0) return Q::decimal("1.0");
    if (a <= Q::decimal("0.0")) return Q::decimal("0.0");
    Q r = Q::decimal("1.0");
    for (int i = 0; i < k; ++i) r = mul_dn(r, a);
    return r;
}
inline Q pow_up_pos(Q a, int k) {
    if (k == 0) return Q::decimal("1.0");
    if (a <= Q::decimal("0.0")) return Q::decimal("0.0");
    Q r = Q::decimal("1.0");
    for (int i = 0; i < k; ++i) r = mul_up(r, a);
    return r;
}

struct IV {
    Q lo, hi;
    IV() : lo(Q::decimal("0.0")), hi(Q::decimal("0.0")) {}
    IV(Q a, Q b) : lo(a), hi(b) {}
    static IV from_rat(long long num, long long den) {
        assert(den > 0);
        return IV(div_dn(Q(num), Q(den)), div_up(Q(num), Q(den)));
    }
};

IV gamma_iv(int m) {
    long long fac = 1, pw = 1;
    for (int i = 1; i <= m; ++i) { fac *= i; pw *= m; }
    return IV::from_rat(fac, pw);
}

struct HallTerm {
    Q inv2p_up, au_lo, au_hi, av_lo, av_hi, wnorm_up;
};

std::vector<HallTerm> make_hall_terms(int m, int sign, Q Cu_up) {
    std::vector<HallTerm> out;
    for (int i = 1; i <= m; ++i) {
        for (int j = 1; j <= m; ++j) {
            int p = i + j - m;
            if (p < 1) continue;
            HallTerm t;
            t.inv2p_up = div_up(Q::decimal("1.0"), Q::decimal("2.0") * p);
            IV au = IV::from_rat(-sign * (2 * i - m), 2 * m * p);
            IV av = IV::from_rat(-sign * (2 * j - m), 2 * m * p);
            t.au_lo = au.lo; t.au_hi = au.hi;
            t.av_lo = av.lo; t.av_hi = av.hi;
            long long num = (long long)i * (m - i) + (long long)j * (m - j);
            long long den = (long long)m * p * p;
            t.wnorm_up = mul_up(Cu_up, sqrt_up(div_up((Q)num, (Q)den)));
            out.push_back(t);
        }
    }
    return out;
}

inline Q mul_iv_hi(Q a_lo, Q a_hi, Q b_lo, Q b_hi) {
    return std::max(std::max(mul_up(a_lo, b_lo), mul_up(a_lo, b_hi)),
                    std::max(mul_up(a_hi, b_lo), mul_up(a_hi, b_hi)));
}

inline Q min_sq(Q lo, Q hi) {
    if (lo <= Q::decimal("0.0") && hi >= Q::decimal("0.0")) return Q::decimal("0.0");
    Q a = std::min(qabs(lo), qabs(hi));
    return mul_dn(a, a);
}

Q dittert_block_lb_at_E(int m, Q uL, Q uR, Q vL, Q vR,
                             Q E_pt, Q rho_hi, Q sig_hi,
                             Q rmin_dn, Q cmin_dn, const IV& gm) {
    Q s_lo = add_dn((Q)m, div_dn(sub_dn(add_dn(uL, vL), E_pt), Q::decimal("2.0")));
    Q s_hi = add_up((Q)m, div_up(sub_up(add_up(uR, vR), E_pt), Q::decimal("2.0")));
    if (s_lo <= Q::decimal("0.0")) return Q::decimal("0.0");
    if (m == 1) return s_lo;

    Q Er_hi = div_up(sub_up(add_up(E_pt, uR), vL), Q::decimal("2.0"));
    Q Ec_hi = div_up(sub_up(add_up(E_pt, vR), uL), Q::decimal("2.0"));
    if (Er_hi < Q::decimal("0.0")) Er_hi = Q::decimal("0.0");
    if (Ec_hi < Q::decimal("0.0")) Ec_hi = Q::decimal("0.0");

    int nm = 5 - m;
    Q denR_base_hi = sub_up(Q::decimal("1.0"), div_dn(uL, (Q)nm));
    Q denC_base_hi = sub_up(Q::decimal("1.0"), div_dn(vL, (Q)nm));
    if (denR_base_hi <= Q::decimal("0.0") || denC_base_hi <= Q::decimal("0.0")) return Q::decimal("0.0");
    Q denR_hi = pow_up_pos(denR_base_hi, nm);
    Q denC_hi = pow_up_pos(denC_base_hi, nm);

    Q numR_lo = std::max(Q::decimal("0.0"), sub_dn(Q::decimal("1.0"), rho_hi));
    Q numC_lo = std::max(Q::decimal("0.0"), sub_dn(Q::decimal("1.0"), sig_hi));
    Q prodR_lo = div_dn(numR_lo, denR_hi);
    Q prodC_lo = div_dn(numC_lo, denC_hi);

    Q facR_lo = sub_dn(Q::decimal("1.0"), div_up(Er_hi, rmin_dn));
    Q facC_lo = sub_dn(Q::decimal("1.0"), div_up(Ec_hi, cmin_dn));
    // Exact AM-GM upper bound on prod_{i in U} r_i <= ((m + uR)/m)^m for negative facR_lo case:
    Q prodR_hi = pow_up_pos(div_up(add_up((Q)m, uR), (Q)m), m);
    Q prodC_hi = pow_up_pos(div_up(add_up((Q)m, vR), (Q)m), m);
    Q prodRp_lo = (facR_lo >= Q::decimal("0.0")) ? mul_dn(prodR_lo, facR_lo) : mul_dn(prodR_hi, facR_lo);
    Q prodCp_lo = (facC_lo >= Q::decimal("0.0")) ? mul_dn(prodC_lo, facC_lo) : mul_dn(prodC_hi, facC_lo);

    Q two_minus_gm_hi = sub_up(Q::decimal("2.0"), gm.lo);
    Q sm_hi = div_up(s_hi, (Q)m);
    Q sub_term_hi = mul_up(two_minus_gm_hi, pow_up_pos(sm_hi, m));

    Q res = sub_dn(add_dn(prodRp_lo, prodCp_lo), sub_term_hi);
    return res > Q::decimal("0.0") ? res : Q::decimal("0.0");
}

Q dittert_block_lb(int m, Q uL, Q uR, Q vL, Q vR,
                        Q EL, Q ER, Q rho_hi, Q sig_hi,
                        Q rmin_dn, Q cmin_dn, const IV& gm) {
    if (m == 1) return dittert_block_lb_at_E(1, uL, uR, vL, vR, ER, rho_hi, sig_hi, rmin_dn, cmin_dn, gm);
    Q v1 = dittert_block_lb_at_E(m, uL, uR, vL, vR, EL, rho_hi, sig_hi, rmin_dn, cmin_dn, gm);
    Q v2 = dittert_block_lb_at_E(m, uL, uR, vL, vR, ER, rho_hi, sig_hi, rmin_dn, cmin_dn, gm);
    return std::min(v1, v2);
}

Q hall_block_lb(int m, const std::vector<HallTerm>& terms,
                     Q uSL, Q uSR, Q vTL, Q vTR,
                     Q ER, Q perp_hi_normed, const IV& gm) {
    Q max_loss_hi = Q::decimal("0.0");
    for (const auto& t : terms) {
        Q L = mul_up(t.inv2p_up, ER);
        L = add_up(L, mul_iv_hi(t.au_lo, t.au_hi, uSL, uSR));
        L = add_up(L, mul_iv_hi(t.av_lo, t.av_hi, vTL, vTR));
        L = add_up(L, mul_up(t.wnorm_up, perp_hi_normed));
        if (L > max_loss_hi) max_loss_hi = L;
    }
    if (max_loss_hi >= Q::decimal("1.0")) return Q::decimal("0.0");
    return mul_dn(gm.lo, pow_dn_pos(sub_dn(Q::decimal("1.0"), max_loss_hi), m));
}

struct Box { Q uL, uR, vL, vR, EL, ER, p1L, p1R; };

long long certify_block_bnb(int l, Q B_hi, Q xL, Q xR,
                            Q Cu_up, Q rmin_dn, Q target_hi,
                            long long max_boxes = 2000000) {
    const int n = 5, m1 = l, m2 = n - l;
    const IV gm1 = gamma_iv(m1), gm2 = gamma_iv(m2);
    const auto t1 = make_hall_terms(m1, +1, Cu_up);
    const auto t2 = make_hall_terms(m2, -1, Cu_up);

    Q coeffUV_dn = div_dn(Q::decimal("5.0"), (Q)(m1 * m2));
    Q Cu2_up = mul_up(Cu_up, Cu_up);
    Q xR2_up = mul_up(xR, xR);
    Q maxUV = sqrt_up(div_up(mul_up(Cu2_up, xR2_up), coeffUV_dn));

    std::vector<Box> stack;
    stack.reserve(65536);
    stack.push_back({-maxUV, maxUV, -maxUV, maxUV, Q::decimal("0.0"), B_hi, Q::decimal("0.0"), (l == 1) ? Q::decimal("0.0") : xR});

    long long visited = 0;
    while (!stack.empty()) {
        Box b = stack.back();
        stack.pop_back();
        visited++;
        if (visited > max_boxes) return -1;

        Q dLo = sub_dn(b.uL, b.vR), dHi = sub_up(b.uR, b.vL);
        Q absD_lo = (dLo <= Q::decimal("0.0") && dHi >= Q::decimal("0.0")) ? Q::decimal("0.0") : std::min(qabs(dLo), qabs(dHi));
        if (absD_lo > b.ER) continue;
        if (b.EL < absD_lo) b.EL = absD_lo;
        if (b.EL > b.ER) continue;

        Q umin2 = min_sq(b.uL, b.uR), vmin2 = min_sq(b.vL, b.vR);
        Q rho_lo = div_dn(mul_dn(coeffUV_dn, umin2), Cu2_up);
        Q sig_lo = div_dn(mul_dn(coeffUV_dn, vmin2), Cu2_up);
        Q rho_hi = sub_up(xR2_up, sig_lo);
        Q sig_hi = sub_up(xR2_up, rho_lo);
        if (rho_lo > rho_hi) continue;

        Q rem2_hi = sub_up(xR2_up, add_dn(rho_lo, sig_lo));
        if (rem2_hi < Q::decimal("0.0")) continue;
        Q p1min2 = mul_dn(b.p1L, b.p1L);
        if (p1min2 > rem2_hi) continue;
        Q p2_hi = sqrt_up(sub_up(rem2_hi, p1min2));
        Q p1_hi = std::min(b.p1R, sqrt_up(rem2_hi));

        Q hLB1 = hall_block_lb(m1, t1, b.uL, b.uR, b.vL, b.vR, b.ER, p1_hi, gm1);
        Q hLB2 = hall_block_lb(m2, t2, b.uL, b.uR, b.vL, b.vR, b.ER, p2_hi, gm2);
        // Quick accept if pure Hall already beats target_hi!
        if (mul_dn(hLB1, hLB2) > target_hi) continue;

        Q prod_lb = Q::decimal("1000.0");
        const int Krho = 16;
        for (int kr = 0; kr < Krho; ++kr) {
            Q rA = (kr == 0) ? rho_lo : add_dn(rho_lo, div_dn(mul_dn(sub_dn(rho_hi, rho_lo), (Q)kr), (Q)Krho));
            Q rB = (kr == Krho - 1) ? rho_hi : add_up(rho_lo, div_up(mul_up(sub_up(rho_hi, rho_lo), (Q)(kr + 1)), (Q)Krho));
            if (rB > rho_hi) rB = rho_hi;
            Q sB = std::min(sig_hi, sub_up(xR2_up, rA));

            Q dLB1 = dittert_block_lb(m1, b.uL, b.uR, b.vL, b.vR, b.EL, b.ER, rB, sB, rmin_dn, rmin_dn, gm1);
            Q dLB2 = dittert_block_lb(m2, -b.uR, -b.uL, -b.vR, -b.vL, b.EL, b.ER, rB, sB, rmin_dn, rmin_dn, gm2);
            Q pr = mul_dn(std::max(hLB1, dLB1), std::max(hLB2, dLB2));
            if (pr < prod_lb) prod_lb = pr;
        }
        if (prod_lb > target_hi) continue;

        Q du = b.uR - b.uL, dv = b.vR - b.vL;
        Q dp = (l == 1) ? -Q::decimal("1.0") : (b.p1R - b.p1L);
        if (du >= dv && du >= dp) {
            Q mid = Q::decimal("0.5") * (b.uL + b.uR);
            Box b1 = b, b2 = b; b1.uR = mid; b2.uL = mid;
            stack.push_back(b1); stack.push_back(b2);
        } else if (dv >= dp) {
            Q mid = Q::decimal("0.5") * (b.vL + b.vR);
            Box b1 = b, b2 = b; b1.vR = mid; b2.vL = mid;
            stack.push_back(b1); stack.push_back(b2);
        } else {
            Q mid = Q::decimal("0.5") * (b.p1L + b.p1R);
            Box b1 = b, b2 = b; b1.p1R = mid; b2.p1L = mid;
            stack.push_back(b1); stack.push_back(b2);
        }
    }
    return visited;
}

bool certify_pd_iv(int m, const std::vector<std::vector<IV>>& A, Q& min_piv_lo) {
    std::vector<std::vector<IV>> L(m, std::vector<IV>(m, IV(0, 0)));
    std::vector<IV> D(m, IV(0, 0));
    min_piv_lo = Q::decimal("1000.0");
    for (int j = 0; j < m; ++j) {
        Q s_lo = A[j][j].lo, s_hi = A[j][j].hi;
        for (int k = 0; k < j; ++k) {
            Q l2_lo = min_sq(L[j][k].lo, L[j][k].hi);
            Q lmax = std::max(qabs(L[j][k].lo), qabs(L[j][k].hi));
            Q l2_hi = mul_up(lmax, lmax);
            s_lo = sub_dn(s_lo, mul_up(l2_hi, D[k].hi));
            s_hi = sub_up(s_hi, mul_dn(l2_lo, D[k].lo));
        }
        if (s_lo <= Q::decimal("0.0")) return false;
        D[j] = IV(s_lo, s_hi);
        if (s_lo < min_piv_lo) min_piv_lo = s_lo;
        L[j][j] = IV(Q::decimal("1.0"), Q::decimal("1.0"));
        for (int i = j + 1; i < m; ++i) {
            Q t_lo = A[i][j].lo, t_hi = A[i][j].hi;
            for (int k = 0; k < j; ++k) {
                Q p1 = mul_dn(L[i][k].lo, L[j][k].lo), p2 = mul_dn(L[i][k].lo, L[j][k].hi);
                Q p3 = mul_dn(L[i][k].hi, L[j][k].lo), p4 = mul_dn(L[i][k].hi, L[j][k].hi);
                Q prod_lo = std::min(std::min(p1, p2), std::min(p3, p4));
                Q prod_hi = mul_iv_hi(L[i][k].lo, L[i][k].hi, L[j][k].lo, L[j][k].hi);
                Q td_lo = (prod_lo >= 0) ? mul_dn(prod_lo, D[k].lo) : mul_dn(prod_lo, D[k].hi);
                Q td_hi = (prod_hi >= 0) ? mul_up(prod_hi, D[k].hi) : mul_up(prod_hi, D[k].lo);
                t_lo = sub_dn(t_lo, td_hi);
                t_hi = sub_up(t_hi, td_lo);
            }
            Q lij_lo = (t_lo >= 0) ? div_dn(t_lo, D[j].hi) : div_dn(t_lo, D[j].lo);
            Q lij_hi = (t_hi >= 0) ? div_up(t_hi, D[j].lo) : div_up(t_hi, D[j].hi);
            L[i][j] = IV(lij_lo, lij_hi);
        }
    }
    return true;
}

void certify_bounds_at_xR(Q xR, Q& b1pos_up, Q& b1neg_up, Q& Cu_up, Q& c1_up, Q& c2_up) {
    Q d_up = mul_up(xR, xR);
    Q one_minus_d_dn = sub_dn(Q::decimal("1.0"), d_up);
    assert(one_minus_d_dn > Q::decimal("0.0"));

    Q lo = Q::decimal("0.0"), hi = Q::decimal("0.99");
    for (int it = 0; it < 50; ++it) {
        Q mid = Q::decimal("0.5") * (lo + hi);
        if (mul_up(add_up(Q::decimal("1.0"), mid), pow_up_pos(sub_up(Q::decimal("1.0"), div_dn(mid, Q::decimal("4.0"))), 4)) < one_minus_d_dn) hi = mid; else lo = mid;
    }
    b1pos_up = hi;
    assert(mul_up(add_up(Q::decimal("1.0"), b1pos_up), pow_up_pos(sub_up(Q::decimal("1.0"), div_dn(b1pos_up, Q::decimal("4.0"))), 4)) < one_minus_d_dn);

    lo = Q::decimal("0.0"); hi = Q::decimal("0.99");
    for (int it = 0; it < 50; ++it) {
        Q mid = Q::decimal("0.5") * (lo + hi);
        if (mul_up(sub_up(Q::decimal("1.0"), mid), pow_up_pos(add_up(Q::decimal("1.0"), div_up(mid, Q::decimal("4.0"))), 4)) < one_minus_d_dn) hi = mid; else lo = mid;
    }
    b1neg_up = hi;
    assert(mul_up(sub_up(Q::decimal("1.0"), b1neg_up), pow_up_pos(add_up(Q::decimal("1.0"), div_up(b1neg_up, Q::decimal("4.0"))), 4)) < one_minus_d_dn);

    Q h_dn = Q::decimal("0.0");
    for (int k = 0; k < 10; ++k) {
        if (k % 2 == 0) h_dn = add_dn(h_dn, div_dn(pow_dn_pos(b1pos_up, k), (Q)(k + 2)));
        else            h_dn = sub_dn(h_dn, div_up(pow_up_pos(b1pos_up, k), (Q)(k + 2)));
    }
    assert(h_dn > Q::decimal("0.0"));

    Q log_up = Q::decimal("0.0");
    for (int k = 0; k < 8; ++k) log_up = add_up(log_up, div_up(pow_up_pos(d_up, k), (Q)(k + 1)));
    log_up = add_up(log_up, div_up(pow_up_pos(d_up, 8), mul_dn(Q::decimal("9.0"), one_minus_d_dn)));

    Cu_up = sqrt_up(div_up(log_up, h_dn));
    c1_up = mul_up(Cu_up, sqrt_up(div_up(Q::decimal("4.0"), Q::decimal("5.0"))));
    c2_up = mul_up(Cu_up, sqrt_up(div_up(Q::decimal("6.0"), Q::decimal("5.0"))));
}

bool certify_E_lt_B_iv(int l, Q Hl, Q B, Q xR, Q cl_up, Q cmin_dn) {
    Q Q_max = mul_up(Hl, add_up((Q)l, mul_up(cl_up, xR)));
    Q E_hi = mul_up(Q::decimal("2.0"), Q_max);
    if (B >= E_hi) return true;
    Q Dmax = mul_up(sqrt_up(Q::decimal("2.0")), mul_up(cl_up, xR));
    // Pure concave quadratic lower bound on Q (NO max(E/2, v)!)
    auto Qlb = [&](Q E, int branch) -> Q {
        return (branch == 1)
            ? sub_dn(E, div_up(mul_up(E, E), cmin_dn))
            : sub_dn(E, div_up(add_up(mul_up(E, E), mul_up(Dmax, Dmax)), mul_dn(Q::decimal("2.0"), cmin_dn)));
    };
    if (B < Dmax) {
        Q r1 = std::min(E_hi, Dmax);
        if (Qlb(B, 1) <= Q_max || Qlb(r1, 1) <= Q_max) return false;
    }
    if (E_hi > Dmax) {
        Q l2 = std::max(B, Dmax);
        if (Qlb(l2, 2) <= Q_max || Qlb(E_hi, 2) <= Q_max) return false;
    }
    return true;
}

bool check_ldlt_for_H(Q H1, Q H2, Q xL, Q xR, Q c1, Q c2, const IV& g5, Q& min_piv) {
    Q cs[3] = {Q::decimal("0.0"), c1, c2};
    Q c_arr[5] = {Q::decimal("0.0"), c1, c2, c2, c1};
    Q Mbar[4][4];
    for (int q = 1; q <= 4; ++q) {
        for (int r = q; r <= 4; ++r) {
            Q val;
            if (q == r) {
                Q e_lo = -mul_up(c_arr[q], xR), e_hi = mul_up(c_arr[q], xR);
                Q eStar = std::max(e_lo, std::min(e_hi, Q::decimal("2.5") - (Q)q));
                val = div_up(mul_up(add_up((Q)q, eStar), sub_up(Q::decimal("5.0") - (Q)q, eStar)), Q::decimal("25.0"));
            } else {
                Q amax = add_up((Q)q, mul_up(c_arr[q], xR));
                Q bmax = add_up((Q)(5 - r), mul_up(c_arr[5 - r], xR));
                Q smax = add_up((Q)(5 - (r - q)), mul_up(c_arr[r - q], xR));
                if (add_up(amax, bmax) <= smax) {
                    val = div_up(mul_up(amax, bmax), Q::decimal("25.0"));
                } else {
                    Q a_lo = sub_dn(smax, bmax);
                    Q halfS = div_up(smax, Q::decimal("2.0"));
                    Q prod_hi = (halfS >= a_lo && halfS <= amax)
                        ? mul_up(halfS, halfS)
                        : std::max(mul_up(a_lo, sub_up(smax, a_lo)), mul_up(amax, sub_up(smax, amax)));
                    val = div_up(prod_hi, Q::decimal("25.0"));
                }
            }
            Mbar[q - 1][r - 1] = val;
            Mbar[r - 1][q - 1] = val;
        }
    }
    Q target_hi = sub_up(g5.hi, mul_dn(xL, xL));
    Q upper_gap = div_up(mul_up(sub_up(Q::decimal("2.0"), g5.lo), target_hi), sub_dn(Q::decimal("1.0"), mul_up(xL, xL)));
    Q H[3] = {Q::decimal("0.0"), H1, H2};
    Q w_lo[4];
    for (int j = 1; j <= 4; ++j) {
        int lj = std::min(j, 5 - j);
        w_lo[j - 1] = div_dn(mul_dn(H[lj], sub_dn((Q)lj, mul_up(cs[lj], xR))), Q::decimal("5.0"));
        if (w_lo[j - 1] <= Q::decimal("0.0")) return false;
    }
    std::vector<std::vector<IV>> Mat(4, std::vector<IV>(4));
    for (int q = 0; q < 4; ++q) {
        for (int r = 0; r < 4; ++r) {
            Q u_hi = mul_up(upper_gap, Mbar[q][r]);
            Mat[q][r] = (q == r) ? IV(sub_dn(w_lo[q], u_hi), sub_dn(w_lo[q], u_hi)) : IV(-u_hi, -u_hi);
        }
    }
    return certify_pd_iv(4, Mat, min_piv);
}

int main() {

    const IV g5 = gamma_iv(5); // 24 / 625
    const Q x_max = div_up(Q::decimal("196.0"), Q::decimal("1000.0"));
    assert(mul_dn(x_max, x_max) >= g5.hi);

    // Check pi(S) <= 1/2 => |S| <= 2 at x_max:
    {
        Q b1p, b1n, Cu, c1, c2;
        certify_bounds_at_xR(x_max, b1p, b1n, Cu, c1, c2);
        assert(sub_dn(Q::decimal("3.0"), mul_up(c2, x_max)) > Q::decimal("2.5"));
    }

    // Build exact contiguous partition of [0, x_max]:
    // [0, 0.08] in 10 steps, [0.08, 0.16] in 40 steps (width 0.002!), [0.16, 0.196] in 6 steps => 56 subintervals!
    std::vector<Q> knots;
    for (int i = 0; i <= 10; ++i) knots.push_back(div_up(Q::decimal("8.0") * i, Q::decimal("1000.0")));
    for (int i = 1; i <= 40; ++i) knots.push_back(div_up(Q::decimal("80.0") + Q::decimal("2.0") * i, Q::decimal("1000.0")));
    for (int i = 1; i <= 6; ++i)  knots.push_back(div_up(Q::decimal("160.0") + Q::decimal("6.0") * i, Q::decimal("1000.0")));
    assert(knots.front() == Q::decimal("0.0") && knots.back() >= x_max);
    int Nsub = (int)knots.size() - 1;

    struct SubRes { bool ok; Q xL, xR, H1, H2, B1, B2, min_piv, b1p, b1n, Cu, c1, c2; long long b1, b2; };
    std::vector<SubRes> results(Nsub);

    #pragma omp parallel for schedule(dynamic)
    for (int s = 0; s < Nsub; ++s) {

        Q xL = knots[s];
        Q xR = knots[s + 1];
        Q b1pos, b1neg, Cu, c1, c2;
        certify_bounds_at_xR(xR, b1pos, b1neg, Cu, c1, c2);
        Q rmin_dn = sub_dn(Q::decimal("1.0"), b1neg);
        Q target_hi = sub_up(g5.hi, mul_dn(xL, xL));

        // Choose ratio H1/H2 ~ 1.25 (near optimal) and find the MINIMUM scale alpha so LDL^T passes with margin!
        Q ratio12 = (xR < Q::decimal("0.145")) ? Q::decimal("1.28") : Q::decimal("1.15");
        Q lo = Q::decimal("0.001"), hi = Q::decimal("0.4");
        for (int it = 0; it < 35; ++it) {
            Q mid = Q::decimal("0.5") * (lo + hi);
            Q mp = Q::decimal("0.0");
            if (check_ldlt_for_H(mid * ratio12, mid, xL, xR, c1, c2, g5, mp)) hi = mid; else lo = mid;
        }
        // Take a tiny 1% safety bump above minimal LDL^T threshold!
        Q H2 = mul_up(hi, Q::decimal("1.01"));
        Q H1 = mul_up(H2, ratio12);
        Q min_piv = Q::decimal("0.0");
        bool pd_ok = check_ldlt_for_H(H1, H2, xL, xR, c1, c2, g5, min_piv);

        Q H[3] = {Q::decimal("0.0"), H1, H2};
        Q B[3] = {Q::decimal("0.0"), Q::decimal("0.0"), Q::decimal("0.0")};
        Q cs[3] = {Q::decimal("0.0"), c1, c2};
        long long nb[3] = {0, 0, 0};
        bool all_ok = pd_ok;

        for (int l = 1; l <= 2 && all_ok; ++l) {
            Q c_pair = sqrt_up(add_up(mul_up(cs[l], cs[l]), mul_up(c2, c2)));
            Q Q_max = mul_up(H[l], add_up((Q)l, mul_up(cs[l], xR)));
            if (add_up(mul_up(Q::decimal("2.0"), Q_max), mul_up(c_pair, xR)) >= Q::decimal("1.0")) { all_ok = false; break; }
            int blo = 1, bhi = (int)qceil(mul_up(Q::decimal("2.0"), Q_max) * Q::decimal("4000.0")) + 1;
            while (blo < bhi) {
                int bmid = (blo + bhi) / 2;
                if (certify_E_lt_B_iv(l, H[l], div_up((Q)bmid, Q::decimal("4000.0")), xR, cs[l], rmin_dn)) bhi = bmid;
                else blo = bmid + 1;
            }
            B[l] = div_up((Q)blo, Q::decimal("4000.0"));
            if (!certify_E_lt_B_iv(l, H[l], B[l], xR, cs[l], rmin_dn)) { all_ok = false; break; }
            nb[l] = certify_block_bnb(l, B[l], xL, xR, Cu, rmin_dn, target_hi, 500000);
            if (nb[l] <= 0) all_ok = false;
        }
        results[s] = {all_ok, xL, xR, H1, H2, B[1], B[2], min_piv, b1pos, b1neg, Cu, c1, c2, nb[1], nb[2]};
    }

    bool all_passed = true;
    long long tot_boxes = 0;
    Q min_piv_all = Q::decimal("1000.0");
    int failed_cnt = 0;
    for (int s = 0; s < Nsub; ++s) {
        const auto& r = results[s];
        std::printf("CERT %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
                    (long long)r.xL.z, (long long)r.xR.z, (long long)r.H1.z, (long long)r.H2.z, (long long)r.B1.z, (long long)r.B2.z,
                    (long long)r.b1p.z, (long long)r.b1n.z, (long long)r.Cu.z, (long long)r.c1.z, (long long)r.c2.z);

        if (!r.ok) {
            all_passed = false;
            failed_cnt++;
            std::printf("FAIL sub %2d [%.4f, %.4f]: H=[%.4f, %.4f] B=[%.4f, %.4f] boxes=[%lld, %lld] piv=%.3e\n",
                        s, r.xL.display(), r.xR.display(), r.H1.display(), r.H2.display(), r.B1.display(), r.B2.display(), r.b1, r.b2, r.min_piv.display());
        } else {
            tot_boxes += r.b1 + r.b2;
            if (r.min_piv < min_piv_all) min_piv_all = r.min_piv;
        }
    }
    if (all_passed) {
        std::printf("==================================================================\n");
        std::printf("n = 5 INTEGER-DIRECTED CERTIFICATE PASSED OVER ALL %d SUBINTERVALS!\n", Nsub);
        std::printf("Total BnB boxes: %lld | Min LDL^T pivot: %.3e\n", tot_boxes, min_piv_all.display());
        std::printf("==================================================================\n");
        return 0;
    } else {
        std::printf("Failed %d / %d subintervals.\n", failed_cnt, Nsub);
        return 1;
    }
}
