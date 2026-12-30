// Rigorous C++17 directed-rounding IEEE-754 interval arithmetic verifier for Dittert's Conjecture in dimension n = 5.
// Compiled with: g++ -O2 -frounding-math -fopenmp -std=c++17 verify_n5.cpp -o verify_n5
// Uses global hardware FE_UPWARD rounding (set & self-tested on every OpenMP thread).

#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cassert>
#include <omp.h>

#pragma STDC FENV_ACCESS ON

inline double add_up(double a, double b) { volatile double r = a + b; return r; }
inline double add_dn(double a, double b) { volatile double r = (-a) + (-b); return -r; }
inline double sub_up(double a, double b) { volatile double r = a - b; return r; }
inline double sub_dn(double a, double b) { volatile double r = (-a) + b; return -r; }
inline double mul_up(double a, double b) { volatile double r = a * b; return r; }
inline double mul_dn(double a, double b) { volatile double r = (-a) * b; return -r; }
inline double div_up(double a, double b) { volatile double r = a / b; return r; }
inline double div_dn(double a, double b) { volatile double r = (-a) / b; return -r; }
inline double sqrt_up(double a) {
    if (a <= 0.0) return 0.0;
    volatile double r = std::sqrt(a);
    double s = r;
    while (mul_dn(s, s) < a) s = std::nextafter(s, INFINITY);
    return s;
}
inline double pow_dn_pos(double a, int k) {
    if (k == 0) return 1.0;
    if (a <= 0.0) return 0.0;
    double r = 1.0;
    for (int i = 0; i < k; ++i) r = mul_dn(r, a);
    return r;
}
inline double pow_up_pos(double a, int k) {
    if (k == 0) return 1.0;
    if (a <= 0.0) return 0.0;
    double r = 1.0;
    for (int i = 0; i < k; ++i) r = mul_up(r, a);
    return r;
}

struct IV {
    double lo, hi;
    IV() : lo(0.0), hi(0.0) {}
    IV(double a, double b) : lo(a), hi(b) {}
    static IV from_rat(long long num, long long den) {
        assert(den > 0);
        volatile double na = (double)(-num) / (double)den;
        volatile double b  = (double)(num) / (double)den;
        return IV(-na, b);
    }
};

IV gamma_iv(int m) {
    long long fac = 1, pw = 1;
    for (int i = 1; i <= m; ++i) { fac *= i; pw *= m; }
    return IV::from_rat(fac, pw);
}

struct HallTerm {
    double inv2p_up, au_lo, au_hi, av_lo, av_hi, wnorm_up;
};

std::vector<HallTerm> make_hall_terms(int m, int sign, double Cu_up) {
    std::vector<HallTerm> out;
    for (int i = 1; i <= m; ++i) {
        for (int j = 1; j <= m; ++j) {
            int p = i + j - m;
            if (p < 1) continue;
            HallTerm t;
            t.inv2p_up = div_up(1.0, 2.0 * p);
            IV au = IV::from_rat(-sign * (2 * i - m), 2 * m * p);
            IV av = IV::from_rat(-sign * (2 * j - m), 2 * m * p);
            t.au_lo = au.lo; t.au_hi = au.hi;
            t.av_lo = av.lo; t.av_hi = av.hi;
            long long num = (long long)i * (m - i) + (long long)j * (m - j);
            long long den = (long long)m * p * p;
            t.wnorm_up = mul_up(Cu_up, sqrt_up(div_up((double)num, (double)den)));
            out.push_back(t);
        }
    }
    return out;
}

inline double mul_iv_hi(double a_lo, double a_hi, double b_lo, double b_hi) {
    return std::max(std::max(mul_up(a_lo, b_lo), mul_up(a_lo, b_hi)),
                    std::max(mul_up(a_hi, b_lo), mul_up(a_hi, b_hi)));
}

inline double min_sq(double lo, double hi) {
    if (lo <= 0.0 && hi >= 0.0) return 0.0;
    double a = std::min(std::fabs(lo), std::fabs(hi));
    return mul_dn(a, a);
}

double dittert_block_lb_at_E(int m, double uL, double uR, double vL, double vR,
                             double E_pt, double rho_hi, double sig_hi,
                             double rmin_dn, double cmin_dn, const IV& gm) {
    double s_lo = add_dn((double)m, div_dn(sub_dn(add_dn(uL, vL), E_pt), 2.0));
    double s_hi = add_up((double)m, div_up(sub_up(add_up(uR, vR), E_pt), 2.0));
    if (s_lo <= 0.0) return 0.0;
    if (m == 1) return s_lo;

    double Er_hi = div_up(sub_up(add_up(E_pt, uR), vL), 2.0);
    double Ec_hi = div_up(sub_up(add_up(E_pt, vR), uL), 2.0);
    if (Er_hi < 0.0) Er_hi = 0.0;
    if (Ec_hi < 0.0) Ec_hi = 0.0;

    int nm = 5 - m;
    double denR_base_hi = sub_up(1.0, div_dn(uL, (double)nm));
    double denC_base_hi = sub_up(1.0, div_dn(vL, (double)nm));
    if (denR_base_hi <= 0.0 || denC_base_hi <= 0.0) return 0.0;
    double denR_hi = pow_up_pos(denR_base_hi, nm);
    double denC_hi = pow_up_pos(denC_base_hi, nm);

    double numR_lo = std::max(0.0, sub_dn(1.0, rho_hi));
    double numC_lo = std::max(0.0, sub_dn(1.0, sig_hi));
    double prodR_lo = div_dn(numR_lo, denR_hi);
    double prodC_lo = div_dn(numC_lo, denC_hi);

    double facR_lo = sub_dn(1.0, div_up(Er_hi, rmin_dn));
    double facC_lo = sub_dn(1.0, div_up(Ec_hi, cmin_dn));
    // Exact AM-GM upper bound on prod_{i in U} r_i <= ((m + uR)/m)^m for negative facR_lo case:
    double prodR_hi = pow_up_pos(div_up(add_up((double)m, uR), (double)m), m);
    double prodC_hi = pow_up_pos(div_up(add_up((double)m, vR), (double)m), m);
    double prodRp_lo = (facR_lo >= 0.0) ? mul_dn(prodR_lo, facR_lo) : mul_dn(prodR_hi, facR_lo);
    double prodCp_lo = (facC_lo >= 0.0) ? mul_dn(prodC_lo, facC_lo) : mul_dn(prodC_hi, facC_lo);

    double two_minus_gm_hi = sub_up(2.0, gm.lo);
    double sm_hi = div_up(s_hi, (double)m);
    double sub_term_hi = mul_up(two_minus_gm_hi, pow_up_pos(sm_hi, m));

    double res = sub_dn(add_dn(prodRp_lo, prodCp_lo), sub_term_hi);
    return res > 0.0 ? res : 0.0;
}

double dittert_block_lb(int m, double uL, double uR, double vL, double vR,
                        double EL, double ER, double rho_hi, double sig_hi,
                        double rmin_dn, double cmin_dn, const IV& gm) {
    if (m == 1) return dittert_block_lb_at_E(1, uL, uR, vL, vR, ER, rho_hi, sig_hi, rmin_dn, cmin_dn, gm);
    double v1 = dittert_block_lb_at_E(m, uL, uR, vL, vR, EL, rho_hi, sig_hi, rmin_dn, cmin_dn, gm);
    double v2 = dittert_block_lb_at_E(m, uL, uR, vL, vR, ER, rho_hi, sig_hi, rmin_dn, cmin_dn, gm);
    return std::min(v1, v2);
}

double hall_block_lb(int m, const std::vector<HallTerm>& terms,
                     double uSL, double uSR, double vTL, double vTR,
                     double ER, double perp_hi_normed, const IV& gm) {
    double max_loss_hi = 0.0;
    for (const auto& t : terms) {
        double L = mul_up(t.inv2p_up, ER);
        L = add_up(L, mul_iv_hi(t.au_lo, t.au_hi, uSL, uSR));
        L = add_up(L, mul_iv_hi(t.av_lo, t.av_hi, vTL, vTR));
        L = add_up(L, mul_up(t.wnorm_up, perp_hi_normed));
        if (L > max_loss_hi) max_loss_hi = L;
    }
    if (max_loss_hi >= 1.0) return 0.0;
    return mul_dn(gm.lo, pow_dn_pos(sub_dn(1.0, max_loss_hi), m));
}

struct Box { double uL, uR, vL, vR, EL, ER, p1L, p1R; };

long long certify_block_bnb(int l, double B_hi, double xL, double xR,
                            double Cu_up, double rmin_dn, double target_hi,
                            long long max_boxes = 2000000) {
    const int n = 5, m1 = l, m2 = n - l;
    const IV gm1 = gamma_iv(m1), gm2 = gamma_iv(m2);
    const auto t1 = make_hall_terms(m1, +1, Cu_up);
    const auto t2 = make_hall_terms(m2, -1, Cu_up);

    double coeffUV_dn = div_dn(5.0, (double)(m1 * m2));
    double Cu2_up = mul_up(Cu_up, Cu_up);
    double xR2_up = mul_up(xR, xR);
    double maxUV = sqrt_up(div_up(mul_up(Cu2_up, xR2_up), coeffUV_dn));

    std::vector<Box> stack;
    stack.reserve(65536);
    stack.push_back({-maxUV, maxUV, -maxUV, maxUV, 0.0, B_hi, 0.0, (l == 1) ? 0.0 : xR});

    long long visited = 0;
    while (!stack.empty()) {
        Box b = stack.back();
        stack.pop_back();
        visited++;
        if (visited > max_boxes) return -1;

        double dLo = sub_dn(b.uL, b.vR), dHi = sub_up(b.uR, b.vL);
        double absD_lo = (dLo <= 0.0 && dHi >= 0.0) ? 0.0 : std::min(std::fabs(dLo), std::fabs(dHi));
        if (absD_lo > b.ER) continue;
        if (b.EL < absD_lo) b.EL = absD_lo;
        if (b.EL > b.ER) continue;

        double umin2 = min_sq(b.uL, b.uR), vmin2 = min_sq(b.vL, b.vR);
        double rho_lo = div_dn(mul_dn(coeffUV_dn, umin2), Cu2_up);
        double sig_lo = div_dn(mul_dn(coeffUV_dn, vmin2), Cu2_up);
        double rho_hi = sub_up(xR2_up, sig_lo);
        double sig_hi = sub_up(xR2_up, rho_lo);
        if (rho_lo > rho_hi) continue;

        double rem2_hi = sub_up(xR2_up, add_dn(rho_lo, sig_lo));
        if (rem2_hi < 0.0) continue;
        double p1min2 = mul_dn(b.p1L, b.p1L);
        if (p1min2 > rem2_hi) continue;
        double p2_hi = sqrt_up(sub_up(rem2_hi, p1min2));
        double p1_hi = std::min(b.p1R, sqrt_up(rem2_hi));

        double hLB1 = hall_block_lb(m1, t1, b.uL, b.uR, b.vL, b.vR, b.ER, p1_hi, gm1);
        double hLB2 = hall_block_lb(m2, t2, b.uL, b.uR, b.vL, b.vR, b.ER, p2_hi, gm2);
        // Quick accept if pure Hall already beats target_hi!
        if (mul_dn(hLB1, hLB2) > target_hi) continue;

        double prod_lb = 1e9;
        const int Krho = 16;
        for (int kr = 0; kr < Krho; ++kr) {
            double rA = (kr == 0) ? rho_lo : add_dn(rho_lo, div_dn(mul_dn(sub_dn(rho_hi, rho_lo), (double)kr), (double)Krho));
            double rB = (kr == Krho - 1) ? rho_hi : add_up(rho_lo, div_up(mul_up(sub_up(rho_hi, rho_lo), (double)(kr + 1)), (double)Krho));
            if (rB > rho_hi) rB = rho_hi;
            double sB = std::min(sig_hi, sub_up(xR2_up, rA));

            double dLB1 = dittert_block_lb(m1, b.uL, b.uR, b.vL, b.vR, b.EL, b.ER, rB, sB, rmin_dn, rmin_dn, gm1);
            double dLB2 = dittert_block_lb(m2, -b.uR, -b.uL, -b.vR, -b.vL, b.EL, b.ER, rB, sB, rmin_dn, rmin_dn, gm2);
            double pr = mul_dn(std::max(hLB1, dLB1), std::max(hLB2, dLB2));
            if (pr < prod_lb) prod_lb = pr;
        }
        if (prod_lb > target_hi) continue;

        double du = b.uR - b.uL, dv = b.vR - b.vL;
        double dp = (l == 1) ? -1.0 : (b.p1R - b.p1L);
        if (du >= dv && du >= dp) {
            double mid = 0.5 * (b.uL + b.uR);
            Box b1 = b, b2 = b; b1.uR = mid; b2.uL = mid;
            stack.push_back(b1); stack.push_back(b2);
        } else if (dv >= dp) {
            double mid = 0.5 * (b.vL + b.vR);
            Box b1 = b, b2 = b; b1.vR = mid; b2.vL = mid;
            stack.push_back(b1); stack.push_back(b2);
        } else {
            double mid = 0.5 * (b.p1L + b.p1R);
            Box b1 = b, b2 = b; b1.p1R = mid; b2.p1L = mid;
            stack.push_back(b1); stack.push_back(b2);
        }
    }
    return visited;
}

bool certify_pd_iv(int m, const std::vector<std::vector<IV>>& A, double& min_piv_lo) {
    std::vector<std::vector<IV>> L(m, std::vector<IV>(m, IV(0, 0)));
    std::vector<IV> D(m, IV(0, 0));
    min_piv_lo = 1e9;
    for (int j = 0; j < m; ++j) {
        double s_lo = A[j][j].lo, s_hi = A[j][j].hi;
        for (int k = 0; k < j; ++k) {
            double l2_lo = min_sq(L[j][k].lo, L[j][k].hi);
            double lmax = std::max(std::fabs(L[j][k].lo), std::fabs(L[j][k].hi));
            double l2_hi = mul_up(lmax, lmax);
            s_lo = sub_dn(s_lo, mul_up(l2_hi, D[k].hi));
            s_hi = sub_up(s_hi, mul_dn(l2_lo, D[k].lo));
        }
        if (s_lo <= 0.0) return false;
        D[j] = IV(s_lo, s_hi);
        if (s_lo < min_piv_lo) min_piv_lo = s_lo;
        L[j][j] = IV(1.0, 1.0);
        for (int i = j + 1; i < m; ++i) {
            double t_lo = A[i][j].lo, t_hi = A[i][j].hi;
            for (int k = 0; k < j; ++k) {
                double p1 = mul_dn(L[i][k].lo, L[j][k].lo), p2 = mul_dn(L[i][k].lo, L[j][k].hi);
                double p3 = mul_dn(L[i][k].hi, L[j][k].lo), p4 = mul_dn(L[i][k].hi, L[j][k].hi);
                double prod_lo = std::min(std::min(p1, p2), std::min(p3, p4));
                double prod_hi = mul_iv_hi(L[i][k].lo, L[i][k].hi, L[j][k].lo, L[j][k].hi);
                double td_lo = (prod_lo >= 0) ? mul_dn(prod_lo, D[k].lo) : mul_dn(prod_lo, D[k].hi);
                double td_hi = (prod_hi >= 0) ? mul_up(prod_hi, D[k].hi) : mul_up(prod_hi, D[k].lo);
                t_lo = sub_dn(t_lo, td_hi);
                t_hi = sub_up(t_hi, td_lo);
            }
            double lij_lo = (t_lo >= 0) ? div_dn(t_lo, D[j].hi) : div_dn(t_lo, D[j].lo);
            double lij_hi = (t_hi >= 0) ? div_up(t_hi, D[j].lo) : div_up(t_hi, D[j].hi);
            L[i][j] = IV(lij_lo, lij_hi);
        }
    }
    return true;
}

void certify_bounds_at_xR(double xR, double& b1pos_up, double& b1neg_up, double& Cu_up, double& c1_up, double& c2_up) {
    double d_up = mul_up(xR, xR);
    double one_minus_d_dn = sub_dn(1.0, d_up);
    assert(one_minus_d_dn > 0.0);

    double lo = 0.0, hi = 0.99;
    for (int it = 0; it < 50; ++it) {
        double mid = 0.5 * (lo + hi);
        if (mul_up(add_up(1.0, mid), pow_up_pos(sub_up(1.0, div_dn(mid, 4.0)), 4)) < one_minus_d_dn) hi = mid; else lo = mid;
    }
    b1pos_up = hi;
    assert(mul_up(add_up(1.0, b1pos_up), pow_up_pos(sub_up(1.0, div_dn(b1pos_up, 4.0)), 4)) < one_minus_d_dn);

    lo = 0.0; hi = 0.99;
    for (int it = 0; it < 50; ++it) {
        double mid = 0.5 * (lo + hi);
        if (mul_up(sub_up(1.0, mid), pow_up_pos(add_up(1.0, div_up(mid, 4.0)), 4)) < one_minus_d_dn) hi = mid; else lo = mid;
    }
    b1neg_up = hi;
    assert(mul_up(sub_up(1.0, b1neg_up), pow_up_pos(add_up(1.0, div_up(b1neg_up, 4.0)), 4)) < one_minus_d_dn);

    double h_dn = 0.0;
    for (int k = 0; k < 10; ++k) {
        if (k % 2 == 0) h_dn = add_dn(h_dn, div_dn(pow_dn_pos(b1pos_up, k), (double)(k + 2)));
        else            h_dn = sub_dn(h_dn, div_up(pow_up_pos(b1pos_up, k), (double)(k + 2)));
    }
    assert(h_dn > 0.0);

    double log_up = 0.0;
    for (int k = 0; k < 8; ++k) log_up = add_up(log_up, div_up(pow_up_pos(d_up, k), (double)(k + 1)));
    log_up = add_up(log_up, div_up(pow_up_pos(d_up, 8), mul_dn(9.0, one_minus_d_dn)));

    Cu_up = sqrt_up(div_up(log_up, h_dn));
    c1_up = mul_up(Cu_up, sqrt_up(div_up(4.0, 5.0)));
    c2_up = mul_up(Cu_up, sqrt_up(div_up(6.0, 5.0)));
}

bool certify_E_lt_B_iv(int l, double Hl, double B, double xR, double cl_up, double cmin_dn) {
    double Q_max = mul_up(Hl, add_up((double)l, mul_up(cl_up, xR)));
    double E_hi = mul_up(2.0, Q_max);
    if (B >= E_hi) return true;
    double Dmax = mul_up(sqrt_up(2.0), mul_up(cl_up, xR));
    // Pure concave quadratic lower bound on Q (NO max(E/2, v)!)
    auto Qlb = [&](double E, int branch) -> double {
        return (branch == 1)
            ? sub_dn(E, div_up(mul_up(E, E), cmin_dn))
            : sub_dn(E, div_up(add_up(mul_up(E, E), mul_up(Dmax, Dmax)), mul_dn(2.0, cmin_dn)));
    };
    if (B < Dmax) {
        double r1 = std::min(E_hi, Dmax);
        if (Qlb(B, 1) <= Q_max || Qlb(r1, 1) <= Q_max) return false;
    }
    if (E_hi > Dmax) {
        double l2 = std::max(B, Dmax);
        if (Qlb(l2, 2) <= Q_max || Qlb(E_hi, 2) <= Q_max) return false;
    }
    return true;
}

bool check_ldlt_for_H(double H1, double H2, double xL, double xR, double c1, double c2, const IV& g5, double& min_piv) {
    double cs[3] = {0.0, c1, c2};
    double c_arr[5] = {0.0, c1, c2, c2, c1};
    double Mbar[4][4];
    for (int q = 1; q <= 4; ++q) {
        for (int r = q; r <= 4; ++r) {
            double val;
            if (q == r) {
                double e_lo = -mul_up(c_arr[q], xR), e_hi = mul_up(c_arr[q], xR);
                double eStar = std::max(e_lo, std::min(e_hi, 2.5 - (double)q));
                val = div_up(mul_up(add_up((double)q, eStar), sub_up(5.0 - (double)q, eStar)), 25.0);
            } else {
                double amax = add_up((double)q, mul_up(c_arr[q], xR));
                double bmax = add_up((double)(5 - r), mul_up(c_arr[5 - r], xR));
                double smax = add_up((double)(5 - (r - q)), mul_up(c_arr[r - q], xR));
                if (add_up(amax, bmax) <= smax) {
                    val = div_up(mul_up(amax, bmax), 25.0);
                } else {
                    double a_lo = sub_dn(smax, bmax);
                    double halfS = div_up(smax, 2.0);
                    double prod_hi = (halfS >= a_lo && halfS <= amax)
                        ? mul_up(halfS, halfS)
                        : std::max(mul_up(a_lo, sub_up(smax, a_lo)), mul_up(amax, sub_up(smax, amax)));
                    val = div_up(prod_hi, 25.0);
                }
            }
            Mbar[q - 1][r - 1] = val;
            Mbar[r - 1][q - 1] = val;
        }
    }
    double target_hi = sub_up(g5.hi, mul_dn(xL, xL));
    double upper_gap = div_up(mul_up(sub_up(2.0, g5.lo), target_hi), sub_dn(1.0, mul_up(xL, xL)));
    double H[3] = {0.0, H1, H2};
    double w_lo[4];
    for (int j = 1; j <= 4; ++j) {
        int lj = std::min(j, 5 - j);
        w_lo[j - 1] = div_dn(mul_dn(H[lj], sub_dn((double)lj, mul_up(cs[lj], xR))), 5.0);
        if (w_lo[j - 1] <= 0.0) return false;
    }
    std::vector<std::vector<IV>> Mat(4, std::vector<IV>(4));
    for (int q = 0; q < 4; ++q) {
        for (int r = 0; r < 4; ++r) {
            double u_hi = mul_up(upper_gap, Mbar[q][r]);
            Mat[q][r] = (q == r) ? IV(sub_dn(w_lo[q], u_hi), sub_dn(w_lo[q], u_hi)) : IV(-u_hi, -u_hi);
        }
    }
    return certify_pd_iv(4, Mat, min_piv);
}

int main() {
    assert(fesetround(FE_UPWARD) == 0);
    assert(add_up(1.0, 1e-300) > 1.0 && add_dn(1.0, 1e-300) == 1.0);

    const IV g5 = gamma_iv(5); // 24 / 625
    const double x_max = div_up(196.0, 1000.0);
    assert(mul_dn(x_max, x_max) >= g5.hi);

    // Check pi(S) <= 1/2 => |S| <= 2 at x_max:
    {
        double b1p, b1n, Cu, c1, c2;
        certify_bounds_at_xR(x_max, b1p, b1n, Cu, c1, c2);
        assert(sub_dn(3.0, mul_up(c2, x_max)) > 2.5);
    }

    // Build exact contiguous partition of [0, x_max]:
    // [0, 0.08] in 10 steps, [0.08, 0.16] in 40 steps (width 0.002!), [0.16, 0.196] in 6 steps => 56 subintervals!
    std::vector<double> knots;
    for (int i = 0; i <= 10; ++i) knots.push_back(div_up(8.0 * i, 1000.0));
    for (int i = 1; i <= 40; ++i) knots.push_back(div_up(80.0 + 2.0 * i, 1000.0));
    for (int i = 1; i <= 6; ++i)  knots.push_back(div_up(160.0 + 6.0 * i, 1000.0));
    assert(knots.front() == 0.0 && knots.back() >= x_max);
    int Nsub = (int)knots.size() - 1;

    struct SubRes { bool ok; double xL, xR, H1, H2, B1, B2, min_piv; long long b1, b2; };
    std::vector<SubRes> results(Nsub);

    #pragma omp parallel for schedule(dynamic)
    for (int s = 0; s < Nsub; ++s) {
        assert(fesetround(FE_UPWARD) == 0);
        assert(add_up(1.0, 1e-300) > 1.0 && add_dn(1.0, 1e-300) == 1.0);

        double xL = knots[s];
        double xR = knots[s + 1];
        double b1pos, b1neg, Cu, c1, c2;
        certify_bounds_at_xR(xR, b1pos, b1neg, Cu, c1, c2);
        double rmin_dn = sub_dn(1.0, b1neg);
        double target_hi = sub_up(g5.hi, mul_dn(xL, xL));

        // Choose ratio H1/H2 ~ 1.25 (near optimal) and find the MINIMUM scale alpha so LDL^T passes with margin!
        double ratio12 = (xR < 0.145) ? 1.28 : 1.15;
        double lo = 0.001, hi = 0.4;
        for (int it = 0; it < 35; ++it) {
            double mid = 0.5 * (lo + hi);
            double mp = 0.0;
            if (check_ldlt_for_H(mid * ratio12, mid, xL, xR, c1, c2, g5, mp)) hi = mid; else lo = mid;
        }
        // Take a tiny 1% safety bump above minimal LDL^T threshold!
        double H2 = mul_up(hi, 1.01);
        double H1 = mul_up(H2, ratio12);
        double min_piv = 0.0;
        bool pd_ok = check_ldlt_for_H(H1, H2, xL, xR, c1, c2, g5, min_piv);

        double H[3] = {0.0, H1, H2};
        double B[3] = {0.0, 0.0, 0.0};
        double cs[3] = {0.0, c1, c2};
        long long nb[3] = {0, 0, 0};
        bool all_ok = pd_ok;

        for (int l = 1; l <= 2 && all_ok; ++l) {
            double c_pair = sqrt_up(add_up(mul_up(cs[l], cs[l]), mul_up(c2, c2)));
            double Q_max = mul_up(H[l], add_up((double)l, mul_up(cs[l], xR)));
            if (add_up(mul_up(2.0, Q_max), mul_up(c_pair, xR)) >= 1.0) { all_ok = false; break; }
            int blo = 1, bhi = (int)std::ceil(mul_up(2.0, Q_max) * 4000.0) + 1;
            while (blo < bhi) {
                int bmid = (blo + bhi) / 2;
                if (certify_E_lt_B_iv(l, H[l], div_up((double)bmid, 4000.0), xR, cs[l], rmin_dn)) bhi = bmid;
                else blo = bmid + 1;
            }
            B[l] = div_up((double)blo, 4000.0);
            if (!certify_E_lt_B_iv(l, H[l], B[l], xR, cs[l], rmin_dn)) { all_ok = false; break; }
            nb[l] = certify_block_bnb(l, B[l], xL, xR, Cu, rmin_dn, target_hi, 500000);
            if (nb[l] <= 0) all_ok = false;
        }
        results[s] = {all_ok, xL, xR, H1, H2, B[1], B[2], min_piv, nb[1], nb[2]};
    }

    bool all_passed = true;
    long long tot_boxes = 0;
    double min_piv_all = 1e9;
    int failed_cnt = 0;
    for (int s = 0; s < Nsub; ++s) {
        const auto& r = results[s];
        if (!r.ok) {
            all_passed = false;
            failed_cnt++;
            std::printf("FAIL sub %2d [%.4f, %.4f]: H=[%.4f, %.4f] B=[%.4f, %.4f] boxes=[%lld, %lld] piv=%.3e\n",
                        s, r.xL, r.xR, r.H1, r.H2, r.B1, r.B2, r.b1, r.b2, r.min_piv);
        } else {
            tot_boxes += r.b1 + r.b2;
            if (r.min_piv < min_piv_all) min_piv_all = r.min_piv;
        }
    }
    if (all_passed) {
        std::printf("==================================================================\n");
        std::printf("n = 5 CERTIFIED 100%% RIGOROUSLY OVER ALL %d SUBINTERVALS!\n", Nsub);
        std::printf("Total BnB boxes: %lld | Min LDL^T pivot: %.3e\n", tot_boxes, min_piv_all);
        std::printf("==================================================================\n");
        return 0;
    } else {
        std::printf("Failed %d / %d subintervals.\n", failed_cnt, Nsub);
        return 1;
    }
}
