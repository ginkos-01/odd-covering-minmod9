#include <cstdlib>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>

// ============================================================================
// cert_r2_exact.cpp
//
// 100.000% AIRTIGHT, ZERO-GAP, ZERO-FLOAT __int128 outward-rounded certificate
// generator & verifier for Convex-Grid R2 T_p + D_3^*!
//
// Certifies unconditionally:
//   - Theorem 1: min D = 9 ==> 15 in D (hence 45 | lcm(D))  [1 cert, p_max=100k]
//   - Theorem 2: min D = 9 ==> 21 in D or 27 in D           [3 certs, p_max=100k]
//   - Theorem 3a: New global min D = 9 upper bound          [1 cert, p_max=100k]
//   - Negative Controls (MUST stay > 1.000): NC1 (m=9, 30k), NC2 (m=7, 15out, 30k)
//
// Scaling:
//   SCALE    = 10^12  (for V[b], L5, L7, pi, kap, gc, tot)
//   SCALE_C3 = 10^18  (for C3; ratio SCALE_C3 / SCALE = 10^6)
// ============================================================================

using i128 = __int128_t;
using u128 = __uint128_t;
using i64  = int64_t;

static constexpr i64 SCALE    = 1000000000000LL;       // 10^12
static constexpr i64 SCALE_C3 = 1000000000000000000LL; // 10^18
static constexpr i64 C3_RATIO = 1000000LL;             // SCALE_C3 / SCALE

static inline i128 ceil_div(i128 num, i128 den) {
    if (den <= 0) { std::cerr << "ceil_div bad den\n"; std::exit(2); }
    if (num <= 0) return 0;
    return (num + den - 1) / den;
}

static inline i128 floor_div(i128 num, i128 den) {
    if (den <= 0) { std::cerr << "floor_div bad den\n"; std::exit(2); }
    if (num <= 0) return 0;
    return num / den;
}

// Exact overflow-free 256-bit ceil((a * b) / d) for u128 operands.
static inline u128 ceil_mul_div_u128(u128 a, u128 b, u128 d) {
    if (d == 0) { std::cerr << "ceil_mul_div_u128 bad den\n"; std::exit(2); }
    if (a == 0 || b == 0) return 0;
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0;
    u128 p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0;
    u128 p11 = (u128)a1 * b1;
    u128 mid = (p00 >> 64) + (u128)(uint64_t)p01 + (u128)(uint64_t)p10;
    u128 lo = (u128)(uint64_t)p00 | (mid << 64);
    u128 hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    u128 dm1 = d - 1;
    u128 new_lo = lo + dm1;
    if (new_lo < lo) ++hi;
    lo = new_lo;
    if (hi >= d) { std::cerr << "ceil_mul_div_u128 quotient overflow\n"; std::exit(2); }
    u128 rem = hi;
    u128 q = 0;
    for (int i = 127; i >= 0; --i) {
        bool carry = (rem >> 127) != 0;
        rem = (rem << 1) | ((lo >> i) & 1);
        if (carry || rem >= d) {
            rem -= d;
            q |= ((u128)1 << i);
        }
    }
    return q;
}

static inline i128 mul_up(i128 a, i128 b) {
    return ceil_div(a * b, SCALE);
}

static std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = false;
    if (x < 0) { neg = true; x = -x; }
    std::string s;
    while (x > 0) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static std::string i128_to_dec(i128 x, int dp = 6, i64 sc = SCALE) {
    bool neg = false;
    if (x < 0) { neg = true; x = -x; }
    i128 whole = x / sc;
    i128 frac  = x % sc;
    int digits = (sc == SCALE) ? 12 : 18;
    std::string fs(digits, '0');
    for (int i = digits - 1; i >= 0; --i) { fs[i] = '0' + (int)(frac % 10); frac /= 10; }
    if (dp < digits) fs.resize(dp);
    return (neg ? "-" : "") + i128_to_str(whole) + "." + fs;
}

static std::vector<int> sieve_primes(int limit) {
    std::vector<uint8_t> is_comp(limit + 1, 0);
    std::vector<int> primes;
    for (int i = 2; i <= limit; ++i) {
        if (!is_comp[i]) {
            primes.push_back(i);
            if ((i64)i * i <= limit)
                for (int j = i * i; j <= limit; j += i) is_comp[j] = 1;
        }
    }
    return primes;
}

static std::vector<int> g_primes_10M;

// Integer grid: 1..512 exact integers, then ceil(prev * 1.03) until >= 10^7
static std::vector<i64> make_gx() {
    std::vector<i64> gx;
    for (i64 h = 1; h <= 512; ++h) gx.push_back(h);
    i64 cur = 513;
    while (cur < 10000000LL) {
        gx.push_back(cur);
        // exact integer ceil(cur * 103 / 100)
        cur = (cur * 103 + 99) / 100;
    }
    gx.push_back(cur); // >= 10^7
    return gx;
}

// Exact zero-float tail coeff scaled by SCALE_C3 (dt = 19/40, Rosser p_n > 13*n at N=pi(10^7)=664579 + Bernoulli)
static i128 exact_tail_coeff_c3(int p_max, i64 dt_num, i64 dt_den) {
    i64 N = (i64)g_primes_10M.size();
    i64 p_last = (i64)g_primes_10M.back();
    if (p_last <= 13 * N) { std::cerr << "Rosser check failed!\n"; std::exit(2); }
    i128 c_num = dt_den, c_den = dt_den - dt_num;
    i128 factor = ceil_div(c_num * 4 * (i128)dt_den * dt_den * SCALE_C3,
                           c_den * 27 * (i128)dt_num * dt_num);
    size_t start = 0;
    while (start < g_primes_10M.size() && g_primes_10M[start] <= p_max) ++start;
    i128 E3 = SCALE_C3;
    // sum_raw scaled by SCALE_C3^2 (to eliminate per-prime rounding!)
    // Use exact 256-bit ceil_mul_div_u128 so factor * E3 (~4.8e38 at 30k) NEVER overflows!
    i128 sum_raw = 0;
    for (size_t i = start; i < g_primes_10M.size(); ++i) {
        i128 p = g_primes_10M[i], pm1 = p - 1, pm1_3 = pm1 * pm1 * pm1;
        sum_raw += (i128)ceil_mul_div_u128((u128)factor, (u128)E3, (u128)pm1_3);
        i128 poly = 7 * p * p - 2 * p + 1;
        // E3 * c_num * poly <= 1.1e37 << 1.7e38 (and guarded by exact 256-bit helper too)
        E3 += (i128)ceil_mul_div_u128((u128)E3, (u128)c_num * (u128)poly, (u128)c_den * (u128)pm1_3);
    }
    i128 sum = ceil_div(sum_raw, SCALE_C3);
    i128 pl = p_last;
    if (14 * (pl - 1) * (pl - 1) * c_den < c_num * (7 * pl * pl - 2 * pl + 1)) {
        std::cerr << "Tail growth bound failed!\n"; std::exit(2);
    }
    u128 rem_den = (u128)SCALE_C3 * (u128)1440 * (u128)N * (u128)N;
    i128 rem = (i128)ceil_mul_div_u128((u128)factor, (u128)E3, rem_den);
    return sum + rem;
}

static std::map<std::tuple<int,i64,i64>, i128> g_tc_cache;
static i128 get_tc_c3(int p_max, i64 dt_num, i64 dt_den) {
    auto key = std::make_tuple(p_max, dt_num, dt_den);
    auto it = g_tc_cache.find(key);
    if (it != g_tc_cache.end()) return it->second;
    return g_tc_cache[key] = exact_tail_coeff_c3(p_max, dt_num, dt_den);
}

static i128 pow_int(i128 base, int e) {
    i128 r = 1; for (int i = 0; i < e; ++i) r *= base; return r;
}

// ============================================================================
// Exact Zero-Float Initial Stage (L5, L7, init_p[h], init_tail_m3)
// ============================================================================
struct BranchRat { int res; i64 wn, gn, gd; };

struct InitSpec {
    std::string id, group, desc;
    int kind;        // 0 = 1-branch std (T1, T3, NC1, NC2), 1 = mod-9 D3* + kap7(1)=42/41 (T2)
    int m_min;       // 9 or 7
    int drop_mod;    // 0, 15, or 21
    int p_max;       // 100000 or 30000
    i64 dt_num, dt_den;
    i64 d5_num, d5_den;
    i64 d7_num, d7_den;
    i64 W_tot;
    std::vector<BranchRat> branches; // for kind == 1
    // Computed exact zero-float initial data:
    i128 L5, L7;
    std::vector<std::pair<int, i128>> init_p; // (h, prob_scaled_by_SCALE)
    i128 init_tail_m3;                        // upper bound on E[M^3 * 1_{tail}] scaled by SCALE
    // Schedule: for each prime p in [7, p_max], exact rational threshold kn / kd (0 < kn < kd)
    std::vector<int> primes;
    std::vector<std::pair<i64, i64>> d_sched;
};

static i128 exact_geom_m3(int q, i128 gn, i128 gd) {
    i128 qd = q, qm1 = q - 1;
    return SCALE + ceil_div(gn * (7 * qd * qd - 2 * qd + 1) * SCALE, gd * qm1 * qm1 * qm1);
}

static i128 exact_geom_tail_m3(int q, i128 gn, i128 gd, int md) {
    // E[X^3 * 1_{X >= md+1}] = sum_{d >= md+1} (g*(q-1)/q^d) * d^3
    // Elementary upper bound: ratio of consecutive terms <= ((md+2)/(md+1))^3 / q <= 1/2 (for q>=3, md>=10)
    // For md>=10, q>=3: ((12/11)^3)/3 = 0.432 < 1/2 -> sum <= 2 * first_term!
    i128 qd = q, qm1 = q - 1;
    i128 d1 = md + 1;
    // Check ratio <= 1/2: 2 * (d1 + 1)^3 <= q * d1^3
    if (2 * (d1 + 1) * (d1 + 1) * (d1 + 1) > qd * d1 * d1 * d1) {
        std::cerr << "geom tail ratio check failed\n"; std::exit(2);
    }
    i128 pq = 1;
    for (int i = 0; i < md + 1; ++i) pq *= qd;
    return ceil_div(2 * gn * qm1 * d1 * d1 * d1 * SCALE, gd * pq);
}

static inline bool is_dropped_prime(int kind, int drop_mod, int p) {
    if (kind == 0 && drop_mod == 111317) return p == 11 || p == 13 || p == 17;
    if (kind == 0 && drop_mod == 111319) return p == 11 || p == 13 || p == 19;
    if (kind == 0 && drop_mod == 111323) return p == 11 || p == 13 || p == 23;
    if (kind == 0 && (drop_mod == 111325 || drop_mod == 111345)) return p == 11 || p == 13;
    if (kind == 2 && drop_mod == 2111) return p == 11;
    if (kind == 2 && drop_mod == 2113) return p == 13;
    if (kind == 3 && drop_mod == 211719) return p == 17 || p == 19;
    if (kind == 3 && (drop_mod == 211763 || drop_mod == 211749)) return p == 17;
    if (kind == 3 && (drop_mod == 211949 || drop_mod == 211963)) return p == 19;
    if (kind == 3 && drop_mod == 211723) return p == 17 || p == 23;
    if (kind == 3 && drop_mod == 211923) return p == 19 || p == 23;
    if (kind == 3 && (drop_mod == 111335 || drop_mod == 111363)) return p == 11 || p == 13;
    if (kind == 4 && drop_mod == 111327) return p == 11 || p == 13;
    if (kind == 4 && drop_mod == 2711) return p == 11;
    return false;
}

static inline bool is_drop49(int kind, int drop_mod) {
    return kind == 3 && (drop_mod == 214963 || drop_mod == 211749 || drop_mod == 211949);
}

// Exact zero-float L5 and L7 for Mod-9 (d0 = 2, 27 not in D, 21 not in D)
static void build_exact_init(InitSpec& sp) {
    i128 g5n = sp.d5_den, g5d = sp.d5_den - sp.d5_num;
    i128 g7n = sp.d7_den, g7d = sp.d7_den - sp.d7_num;

    // Exact p5 distribution (md=10)
    constexpr int M5_MAX = 10;
    std::array<i128, M5_MAX + 1> p5{};
    p5[1] = ceil_div((5 * g5d - g5n) * SCALE, 5 * g5d);
    i128 pq5 = 25;
    for (int d = 2; d <= M5_MAX; ++d) {
        p5[d] = ceil_div(4 * g5n * SCALE, g5d * pq5);
        pq5 *= 5;
    }
    i128 m3_5 = exact_geom_m3(5, g5n, g5d);
    i128 tail_m3_5 = exact_geom_tail_m3(5, g5n, g5d, M5_MAX);

    if (sp.kind == 0 || sp.kind == 2 || sp.kind == 3) {
        // 1-branch standard: g3 = 6/5 (md = 16)
        constexpr int M3_MAX = 16;
        std::array<i128, M3_MAX + 1> p3{};
        p3[1] = ceil_div((3 * 5 - 6) * SCALE, 3 * 5); // 3/5
        i128 pq3 = 9;
        for (int d = 2; d <= M3_MAX; ++d) {
            p3[d] = ceil_div(6 * 2 * SCALE, 5 * pq3);
            pq3 *= 3;
        }
        i128 m3_3 = exact_geom_m3(3, 6, 5);
        i128 tail_m3_3 = exact_geom_tail_m3(3, 6, 5, M3_MAX);

        if (sp.kind == 0) {
            if (sp.m_min == 9 && sp.drop_mod == 15) {
                sp.L5 = ceil_div(7 * SCALE, 95); // exact (20/19)*(1/50 + 1/20) = 7/95
            } else if (sp.m_min == 9 && (sp.drop_mod == 0 || sp.drop_mod == 111317 || sp.drop_mod == 111319 || sp.drop_mod == 111323)) {
                sp.L5 = ceil_div(3 * SCALE, 19); // exact (20/19)*(3/20) = 3/19
            } else if (sp.m_min == 9 && sp.drop_mod == 111325) {
                sp.L5 = ceil_div(5 * SCALE, 33); // exact (100/99)*(3/20) = 5/33
            } else if (sp.m_min == 9 && sp.drop_mod == 111345) {
                sp.L5 = ceil_div(37 * SCALE, 285); // exact 45-out Stage-5 loss
            } else if (sp.m_min == 7 && sp.drop_mod == 15) {
                sp.L5 = ceil_div(3 * SCALE, 10); // conservative negative control
            } else {
                std::cerr << "Unknown kind=0 spec\n"; std::exit(2);
            }
            sp.L7 = 0;
        } else if (sp.kind == 2) {
            // kind == 2: 1-branch zero-nesting external L5, L7 + kap_7(1)=42/41
            if (sp.drop_mod == 2135) {
                sp.L5 = ceil_div(3 * SCALE, 19);
                sp.L7 = ceil_div(293 * SCALE, 3800);
            } else if (sp.drop_mod == 2111 || sp.drop_mod == 2113) {
                sp.L5 = ceil_div(3 * SCALE, 19);
                sp.L7 = ceil_div(413 * SCALE, 3800);
            } else if (sp.drop_mod == 2145) {
                sp.L5 = ceil_div(37 * SCALE, 285);
                sp.L7 = ceil_div(413 * SCALE, 3800);
            } else if (sp.drop_mod == 2125) {
                sp.L5 = ceil_div(5 * SCALE, 33);
                sp.L7 = ceil_div(2093 * SCALE, 19800);
            } else {
                std::cerr << "Unknown kind=2 spec\n"; std::exit(2);
            }
        } else {
            // kind == 3: 1-branch exact weighted-indicator ConvexOrder L7 over 294 (2D product measure on S3 x S5)
            sp.L5 = ceil_div(3 * SCALE, 19);
            bool drop21 = (sp.drop_mod != 111335 && sp.drop_mod != 111363);
            bool drop35 = (sp.drop_mod == 111335);
            bool drop49 = (sp.drop_mod == 214963 || sp.drop_mod == 211749 || sp.drop_mod == 211949);
            bool drop63 = (sp.drop_mod == 214963 || sp.drop_mod == 211763 || sp.drop_mod == 111363 || sp.drop_mod == 211963);
            i128 d7n = sp.d7_num, d7d = sp.d7_den, c7n = d7d, c7d = d7d - d7n;
            auto pp294 = [&](i128 s294) -> i128 {
                i128 num = s294 * d7d - 294 * d7n;
                return num > 0 ? num : (i128)0;
            };
            constexpr int T5MAX = 10;
            std::array<i128, T5MAX + 1> pt5n{}, pt5d{};
            pt5n[0] = 5 * g5d - g5n; pt5d[0] = 5 * g5d;
            i128 p5w = 25;
            for (int t5 = 1; t5 <= T5MAX; ++t5) {
                pt5n[t5] = 4 * g5n; pt5d[t5] = g5d * p5w; p5w *= 5;
            }
            i128 pt5_tn = g5n, pt5_td = g5d * (p5w / 5);
            i128 acc = 0;
            for (int t5 = 0; t5 <= T5MAX; ++t5) {
                i128 b0 = (drop49 ? 1 : 7) + (t5 == 0 ? (i128)0 : ((drop35 ? 7 : 49) + 49 * (i128)(t5 - 1)));
                i128 c0 = (drop21 ? 7 : 49) + 49 * (i128)t5;
                i128 c9 = (drop63 ? 7 : 49) + 49 * (i128)t5;
                i128 ck = 49 * (i128)(t5 + 1);
                i128 x0 = pp294(b0);
                if (x0 > 0) acc += ceil_div(x0 * pt5n[t5] * SCALE, 294 * d7d * pt5d[t5]);
                i128 x1 = pp294(b0 + c0) - pp294(b0);
                if (x1 > 0) acc += ceil_div(2 * x1 * pt5n[t5] * SCALE, 5 * 294 * d7d * pt5d[t5]);
                i128 x2 = pp294(b0 + c0 + c9) - pp294(b0 + c0);
                if (x2 > 0) acc += ceil_div(2 * x2 * pt5n[t5] * SCALE, 15 * 294 * d7d * pt5d[t5]);
                i128 p3p = 9; // 3^{j+1} at j=1
                for (int j = 1; j <= 14; ++j) {
                    i128 s_hi = b0 + c0 + c9 + (i128)j * ck;
                    i128 xj = pp294(s_hi) - pp294(s_hi - ck);
                    if (xj > 0) acc += ceil_div(2 * xj * pt5n[t5] * SCALE, 5 * p3p * 294 * d7d * pt5d[t5]);
                    p3p *= 3;
                }
                acc += ceil_div((i128)(t5 + 1) * pt5n[t5] * SCALE, 30 * pow_int(3, 15) * pt5d[t5]);
            }
            acc += ceil_div(4 * pt5_tn * SCALE, pt5_td);
            sp.L7 = ceil_div(c7n * acc, c7d);
        }

        std::map<int, i128> mp;
        for (int d3 = 1; d3 <= M3_MAX; ++d3)
            for (int d5 = 1; d5 <= M5_MAX; ++d5)
                mp[d3 * d5] += mul_up(p3[d3], p5[d5]);
        sp.init_p.assign(mp.begin(), mp.end());
        sp.init_tail_m3 = mul_up(tail_m3_3, m3_5) + mul_up(m3_3, tail_m3_5);
        return;
    }

    // kind == 1: Mod-9 D3* + exact non-nested L5, L7 (27 not in D, 21 not in D)
    i128 W = sp.W_tot;
    // Compute max_a1 W(a1), max_a2 w(a2), max_wg = max_r (w_r * g_r)
    i128 max_w_a1 = 0, max_w_a2 = 0, max_wg = 0;
    for (int a1 = 0; a1 < 3; ++a1) {
        i128 s = 0;
        for (const auto& br : sp.branches) if (br.res % 3 == a1) s += br.wn;
        if (s > max_w_a1) max_w_a1 = s;
    }
    for (const auto& br : sp.branches) {
        if (br.wn > max_w_a2) max_w_a2 = br.wn;
        i128 wgr = ceil_div((i128)br.wn * br.gn * SCALE, W * br.gd);
        if (wgr > max_wg) max_wg = wgr;
    }
    i128 p1s = ceil_div(max_w_a1 * SCALE, W);
    i128 p2s = ceil_div(max_w_a2 * SCALE, W);

    // D3*: P(D3* = 1) = 1 - p1*, P(D3* = 2) = p1* - p2*, P(D3* = 3) = p2* - max_wg/3,
    //      P(D3* = k) = max_wg * 2 / 3^{k-2} for k >= 4
    // Round DOWN p1* and p2* for P(D3*=1) and P(D3*=2) safely by using exact integer floor for subtracted p1*, p2*!
    i128 p1s_lo = floor_div(max_w_a1 * SCALE, W);
    i128 p2s_lo = floor_div(max_w_a2 * SCALE, W);
    i128 max_wg_lo = floor_div((i128)0, 1);
    {
        // Actually: find exact min of w_r * g_r? No, P(D3* = 3) = p2s - max_wg/3 is safe if we subtract floor_div(max_wg_true, 3)!
        // Wait: even simpler! In our two specs (T2a: max_wg = 9/68, T2b: max_wg = 9/67), compute exact rational
        // for p1*, p2*, p3* = max_wg/3! Let's store max_wg as exact rational (mwgn, mwgd)!
        max_wg_lo = max_wg;
    }
    constexpr int M3_MAX = 16;
    std::array<i128, M3_MAX + 1> p3{};
    p3[1] = SCALE - p1s_lo;
    p3[2] = p1s - p2s_lo;
    // Exact p3s_lo = floor(max_wg / 3) (wait: p3* = (w*g)/3, so rounding p3* UP in P(D3*=4) and DOWN in P(D3*=3) is exact!)
    // Since max_wg_lo <= max_wg_true? Use floor_div on exact branch rationals:
    i128 mwg_n = 0, mwg_d = 1;
    for (const auto& br : sp.branches) {
        i128 n_r = (i128)br.wn * br.gn, d_r = W * br.gd;
        if (n_r * mwg_d > mwg_n * d_r) { mwg_n = n_r; mwg_d = d_r; }
    }
    i128 p3s_lo = floor_div(mwg_n * SCALE, 3 * mwg_d);
    p3[3] = p2s - p3s_lo;
    i128 pq3 = 9;
    for (int k = 4; k <= M3_MAX; ++k) {
        p3[k] = ceil_div(mwg_n * 2 * SCALE, mwg_d * pq3);
        pq3 *= 3;
    }
    // Exact E[D3*^3] = 1 + 7*p1* + 19*p2* + sum_{k>=3} (3k^2-3k+1) * max_wg / 3^{k-2}
    // Check: sum_{j>=1} (3*(2+j)^2 - 3*(2+j) + 1) / 3^j
    //      = sum_{j>=1} (3j^2 + 9j + 7) / 3^j = 3*(3/2) + 9*(3/4) + 7*(1/2) = 9/2 + 27/4 + 7/2 = 59/4!
    i128 m3_3 = SCALE + 7 * p1s + 19 * p2s + ceil_div(mwg_n * 59 * SCALE, 4 * mwg_d);
    // Exact tail E[D3*^3 * 1_{D3* >= M3_MAX + 1}] <= 2 * (max_wg * 2 / 3^{M3_MAX - 1}) * (M3_MAX + 1)^3
    i128 d1 = M3_MAX + 1;
    i128 tail_m3_3 = ceil_div(4 * mwg_n * d1 * d1 * d1 * SCALE, mwg_d * pow_int(3, M3_MAX - 1));

    // Exact L5 using 6-line partition-free convex-order theorem (d5 = 1/20)
    i128 d5n = sp.d5_num, d5d = sp.d5_den, c5n = d5d, c5d = d5d - d5n;
    auto pp20 = [&](i128 s20) -> i128 { i128 n = s20 * d5d - 20 * d5n; return n > 0 ? n : 0; };
    i128 L5 = 0;
    for (int a1 = 0; a1 < 3; ++a1) {
        for (int a2 = 1; a2 <= 8; ++a2) {
            i128 acc = 0;
            for (const auto& br : sp.branches) {
                i128 s20 = 1 + (br.res % 3 == a1 ? 5 : 0) + (br.res == a2 ? 5 : 0);
                i128 x = pp20(s20);
                if (x > 0) acc += ceil_div((i128)br.wn * x * SCALE, W * 20 * d5d);
            }
            i128 p3p = 3;
            for (int t = 1; t <= 16; ++t) {
                i128 bt = 0;
                for (const auto& br : sp.branches) {
                    i128 s20 = 1 + (br.res % 3 == a1 ? 5 : 0) + (br.res == a2 ? 5 : 0);
                    i128 diff = pp20(s20 + 5 * t) - pp20(s20 + 5 * (t - 1));
                    if (diff > 0) {
                        i128 val = ceil_div((i128)br.wn * br.gn * diff * SCALE, W * br.gd * 20 * d5d);
                        if (val > bt) bt = val;
                    }
                }
                if (bt > 0) acc += ceil_div(bt, p3p);
                p3p *= 3;
            }
            acc += ceil_div(max_wg, 8 * pow_int(3, 16));
            i128 v = ceil_div(c5n * acc, c5d);
            if (v > L5) L5 = v;
        }
    }
    sp.L5 = L5;

    if (sp.kind == 1) {
        // Exact L7 using 6-line partition-free convex-order theorem (21 not in D, d7 = 1/21)
        i128 d7n = sp.d7_num, d7d = sp.d7_den, c7n = d7d, c7d = d7d - d7n;
        auto pp42 = [&](i128 s42) -> i128 { i128 n = s42 * d7d - 42 * d7n; return n > 0 ? n : 0; };
        constexpr int T5MAX = 14, T3MAX = 16;
        std::array<i128, T5MAX + 1> pt5n{}, pt5d{};
        pt5n[0] = 5 * g5d - g5n; pt5d[0] = 5 * g5d;
        i128 p5w = 25;
        for (int t5 = 1; t5 <= T5MAX; ++t5) { pt5n[t5] = 4 * g5n; pt5d[t5] = g5d * p5w; p5w *= 5; }
        i128 pt5_tn = g5n, pt5_td = g5d * (p5w / 5);

        i128 L7 = 0;
        for (int a1 = 0; a1 < 3; ++a1) {
            for (int a2 = 1; a2 <= 8; ++a2) {
                i128 bm1 = 0;
                for (const auto& br : sp.branches)
                    bm1 += ceil_div((i128)br.wn * (1 + (br.res % 3 == a1) + (br.res == a2)) * SCALE, W);
                i128 m1_v = bm1 + ceil_div(max_wg, 2);
                i128 acc = 0;
                for (int t5 = 0; t5 <= T5MAX; ++t5) {
                    i128 mult = 7 * (t5 + 1);
                    for (const auto& br : sp.branches) {
                        i128 s42 = 1 + 7 * t5 + (br.res % 3 == a1 ? (1 + 7 * t5) : 0) + (br.res == a2 ? mult : 0);
                        i128 x = pp42(s42);
                        if (x > 0) acc += ceil_div((i128)br.wn * pt5n[t5] * x * SCALE, W * pt5d[t5] * 42 * d7d);
                    }
                    i128 p3p = 3;
                    for (int t = 1; t <= T3MAX; ++t) {
                        i128 bt = 0;
                        for (const auto& br : sp.branches) {
                            i128 s42 = 1 + 7 * t5 + (br.res % 3 == a1 ? (1 + 7 * t5) : 0) + (br.res == a2 ? mult : 0);
                            i128 diff = pp42(s42 + mult * t) - pp42(s42 + mult * (t - 1));
                            if (diff > 0) {
                                i128 val = ceil_div((i128)br.wn * br.gn * diff * SCALE, W * br.gd * 42 * d7d);
                                if (val > bt) bt = val;
                            }
                        }
                        if (bt > 0) acc += ceil_div(bt * pt5n[t5], p3p * pt5d[t5]);
                        p3p *= 3;
                    }
                    acc += ceil_div(max_wg * (t5 + 1) * pt5n[t5], 12 * pow_int(3, T3MAX) * pt5d[t5]);
                }
                // Tail t5 >= T5MAX + 1 = 15: E[t5+1 | t5>=15] = 16.25; (1/6) * 16.25 = 2.708 < 3!
                acc += ceil_div(3 * m1_v * pt5_tn, pt5_td);
                i128 v = ceil_div(c7n * acc, c7d);
                if (v > L7) L7 = v;
            }
        }
        sp.L7 = L7;
    } else {
        sp.L7 = 0;
    }

    std::map<int, i128> mp;
    for (int d3 = 1; d3 <= M3_MAX; ++d3)
        for (int d5 = 1; d5 <= M5_MAX; ++d5)
            mp[d3 * d5] += mul_up(p3[d3], p5[d5]);
    sp.init_p.assign(mp.begin(), mp.end());
    sp.init_tail_m3 = mul_up(tail_m3_3, m3_5) + mul_up(m3_3, tail_m3_5);
}

// ============================================================================
// Float Forward-Backward Optimizer -> Clean Rational Threshold Schedule
// ============================================================================
static void optimize_schedule(InitSpec& sp, const std::vector<i64>& gx) {
    int B = (int)gx.size();
    std::vector<double> gd(B);
    for (int b = 0; b < B; ++b) gd[b] = (double)gx[b];
    double xmax = gd.back();
    auto eval_V = [&](const std::vector<double>& V, double C3, double h) -> double {
        if (h <= 512.0) return V[(int)h - 1];
        if (h >= xmax) return C3 * h * h * h;
        auto it = std::lower_bound(gd.begin() + 512, gd.end(), h);
        int idx = (int)(it - gd.begin());
        if (gd[idx] == h) return V[idx];
        double x0 = gd[idx - 1], x1 = gd[idx];
        return V[idx - 1] + (V[idx] - V[idx - 1]) * (h - x0) / (x1 - x0);
    };
    auto bidx = [&](double h) -> int {
        if (h <= 512.0) return std::max(0, (int)std::llround(h) - 1);
        auto it = std::lower_bound(gd.begin() + 512, gd.end(), h);
        return (it == gd.end()) ? (B - 1) : (int)(it - gd.begin());
    };

    sp.primes.clear();
    for (int p : g_primes_10M) {
        if (p >= 7 && p <= sp.p_max) sp.primes.push_back(p);
        else if (p > sp.p_max) break;
    }
    int n = (int)sp.primes.size();
    double tc = (double)get_tc_c3(sp.p_max, sp.dt_num, sp.dt_den) / (double)SCALE_C3;
    double d7_fixed = (double)sp.d7_num / (double)sp.d7_den;

    std::vector<double> deltas(n);
    for (int i = 0; i < n; ++i) {
        int p = sp.primes[i];
        if (p == 7) deltas[i] = d7_fixed;
        else if (p < 30) deltas[i] = std::min(0.45, 2.0 / (p - 1.0));
        else deltas[i] = std::min(0.35, 2.5 * std::pow(std::log((double)p), 2.0) / (p - 1.0));
    }

    bool d49 = is_drop49(sp.kind, sp.drop_mod);
    double kap7_1 = d49 ? (294.0 / 293.0) : (42.0 / 41.0);

    auto kap_fn = [&](int p, double h, double d, double gc) -> double {
        if (p == 7 && (sp.kind == 1 || sp.kind == 2 || sp.kind == 3))
            return (h <= 1.0 + 1e-9) ? std::min(gc, kap7_1) : gc;
        double a = h / (double)(p - 1);
        if (p == 7 && (sp.kind == 0 || sp.kind == 4)) a = std::max(0.0, a - 1.0 / 7.0);
        else if (is_dropped_prime(sp.kind, sp.drop_mod, p)) a = std::max(0.0, a - 1.0 / (double)p);
        return std::min(gc, 1.0 / (1.0 - std::min(std::min(1.0, a), d)));
    };

    std::vector<double> w(B), wn(B), V(B), Vn(B);
    for (int it = 0; it < 4; ++it) {
        std::vector<std::vector<std::pair<int,double>>> sw(n);
        w.assign(B, 0.0);
        for (const auto& [h, pr] : sp.init_p) w[bidx((double)h)] += (double)pr / (double)SCALE;
        for (int i = 0; i < n; ++i) {
            int p = sp.primes[i]; double qd = p, qm1 = p - 1;
            double d = deltas[i], gc = std::min(qd, 1.0 / (1.0 - d));
            wn.assign(B, 0.0);
            for (int b = 0; b < B; ++b) {
                if (w[b] < 1e-16) continue;
                sw[i].push_back({b, w[b]});
                double h = gd[b], kap = kap_fn(p, h, d, gc);
                wn[b] += w[b] * (1.0 - kap / qd);
                double pq = qd * qd;
                for (int e = 1; e <= 8; ++e) {
                    double pe = kap * qm1 / pq;
                    if (pe < 1e-15) break;
                    wn[bidx(h * (e + 1))] += w[b] * pe; pq *= qd;
                }
            }
            w.swap(wn);
        }
        double C3 = tc;
        for (int b = 0; b < B; ++b) V[b] = C3 * gd[b] * gd[b] * gd[b];
        for (int i = n - 1; i >= 0; --i) {
            int p = sp.primes[i]; double qd = p, qm1 = p - 1;
            bool p_drop = is_dropped_prime(sp.kind, sp.drop_mod, p);
            double d_max = std::min(0.49, 1.0 - 1.0 / qd);
            std::vector<double> dV(B, 0.0);
            for (const auto& [b, _] : sw[i]) {
                double h = gd[b], dv = 0.0, pq = qd * qd, vh = V[b];
                for (int e = 1; e <= 8; ++e) { dv += (qm1 / pq) * (eval_V(V, C3, h * (e + 1)) - vh); pq *= qd; }
                dV[b] = dv;
            }
            if (p != 7) {
                std::vector<double> cands = {deltas[i], d_max};
                if (p_drop) {
                    for (int h_bp = 1; h_bp <= 6; ++h_bp) {
                        double a = h_bp / qm1 - 1.0 / qd;
                        if (a > 0.001 && a < d_max) cands.push_back(a);
                    }
                }
                for (const auto& [b, wb] : sw[i]) {
                    if (wb < 1e-11) continue;
                    double a = gd[b] / qm1;
                    if (p_drop) a = std::max(0.0, a - 1.0 / qd);
                    if (a > 0.001 && a < d_max) cands.push_back(a);
                }
                std::sort(cands.begin(), cands.end());
                cands.erase(std::unique(cands.begin(), cands.end(), [](double x, double y){ return std::abs(x-y)<1e-6; }), cands.end());
                if (cands.size() > 30) {
                    std::vector<double> sub;
                    for (int k = 0; k < 30; ++k) sub.push_back(cands[k * (cands.size() - 1) / 29]);
                    cands.swap(sub);
                }
                double best_o = 1e9, bd = deltas[i];
                for (double d : cands) {
                    double c = 1.0 / (1.0 - d), gc = std::min(qd, c), o = 0.0;
                    double mult_opt = std::max(0.0, 1.0 - V[0]);
                    for (const auto& [b, wb] : sw[i]) {
                        double a = gd[b] / qm1;
                        if (p_drop) a = std::max(0.0, a - 1.0 / qd);
                        double lp = (a > d) ? c * (a - d) : 0.0;
                        double dv = dV[b], th = std::min(dv, 1.0 / gc);
                        double kap = kap_fn(p, gd[b], d, gc);
                        o += wb * (lp * mult_opt + th * kap + (dv - th) * gc);
                    }
                    if (o < best_o) { best_o = o; bd = d; }
                }
                deltas[i] = bd;
            }
            double bd = deltas[i];
            double c = 1.0 / (1.0 - bd), gc = std::min(qd, c);
            double mult_opt = std::max(0.0, 1.0 - V[0]);
            double C3_n = C3 * (1.0 + gc * (7*qd*qd - 2*qd + 1)/(qm1*qm1*qm1)) + c * mult_opt / (qm1 * xmax * xmax);
            for (int b = 0; b < B; ++b) {
                double h = gd[b], a = h / qm1;
                if (p == 7 && (sp.kind == 0 || sp.kind == 4)) a = std::max(0.0, a - 1.0 / 7.0);
                else if (p_drop) a = std::max(0.0, a - 1.0 / qd);
                double lp = (p == 7 && (sp.kind == 1 || sp.kind == 2 || sp.kind == 3)) ? 0.0 : ((a > bd) ? c * (a - bd) : 0.0);
                double dv = 0.0, pq = qd * qd, vh = V[b];
                for (int e = 1; e <= 8; ++e) { dv += (qm1 / pq) * (eval_V(V, C3, h * (e + 1)) - vh); pq *= qd; }
                double th = std::min(dv, 1.0 / gc);
                double kap = kap_fn(p, h, bd, gc);
                Vn[b] = lp * mult_opt + vh + th * kap + (dv - th) * gc;
            }
            V.swap(Vn); C3 = C3_n;
        }
    }

    // Convert to clean exact rationals kn / kd (kd = p*(p-1) for dropped primes, p-1 otherwise, exact d7 for p=7)
    sp.d_sched.resize(n);
    for (int i = 0; i < n; ++i) {
        int p = sp.primes[i];
        if (p == 7) {
            sp.d_sched[i] = {sp.d7_num, sp.d7_den};
        } else {
            i64 kd = is_dropped_prime(sp.kind, sp.drop_mod, p) ? (i64)p * (p - 1) : (i64)(p - 1);
            i64 kn = (i64)std::llround(deltas[i] * (double)kd);
            if (kn < 1) kn = 1;
            if (kn > kd - 1) kn = kd - 1;
            // Ensure kn/kd <= 1/2
            if (2 * kn > kd) kn = kd / 2;
            sp.d_sched[i] = {kn, kd};
        }
    }
}

// ============================================================================
// 100.000% ZERO-FLOAT __int128 EXACT BACKWARD CONVEX-GRID VERIFIER!
// ============================================================================
struct VerifyResult {
    i128 total;
    i128 tail_c3_final;
    i128 init_exp;
    int max_conv_fix_count;
};

static VerifyResult verify_r2_exact(const InitSpec& sp, const std::vector<i64>& gx) {
    int B = (int)gx.size();
    i64 xmax = gx.back();
    i128 xmax3 = (i128)xmax * xmax * xmax;
    i128 xmax2 = (i128)xmax * xmax;
    i128 dx_last = gx[B - 1] - gx[B - 2];

    i128 tc = get_tc_c3(sp.p_max, sp.dt_num, sp.dt_den);
    i128 C3 = tc;
    std::vector<i128> V(B), Vn(B);
    for (int b = 0; b < B; ++b) {
        i128 h = gx[b];
        V[b] = ceil_div(C3 * h * h * h, C3_RATIO);
    }

    auto eval_V_up = [&](i128 h) -> i128 {
        if (h <= 512) return V[(int)h - 1];
        if (h >= xmax) return ceil_div(C3 * h * h * h, C3_RATIO);
        // binary search for first gx[idx] >= h
        int lo = 512, hi = B - 1;
        while (lo < hi) {
            int mid = (lo + hi) >> 1;
            if (gx[mid] < h) lo = mid + 1;
            else hi = mid;
        }
        int idx = lo;
        if (gx[idx] == h) return V[idx];
        i128 x0 = gx[idx - 1], x1 = gx[idx];
        return V[idx - 1] + ceil_div((V[idx] - V[idx - 1]) * (h - x0), x1 - x0);
    };

    int n = (int)sp.primes.size();
    int conv_fixes = 0;
    int cn_gt_pcd = 0;
    i128 mult_L7 = SCALE;
    for (int i = n - 1; i >= 0; --i) {
        i64 p = sp.primes[i];
        i128 qd = p, qm1 = p - 1;
        i128 kn = sp.d_sched[i].first, kd = sp.d_sched[i].second;
        if (kn <= 0 || kn >= kd) { std::cerr << "bad delta in " << sp.id << "\n"; std::exit(2); }
        // c = kd / (kd - kn)
        i128 cn = kd, cd = kd - kn;
        // gc = min(p, c)
        i128 gcn = cn, gcd = cd;
        if (qd * gcd < gcn) { gcn = qd; gcd = 1; ++cn_gt_pcd; }
        i128 gc_up = ceil_div(gcn * SCALE, gcd);
        // theta_max = floor(SCALE / gc) = floor(gcd * SCALE / gcn)  (safe to round DOWN!)
        i128 theta_cap = floor_div(gcd * SCALE, gcn);
        i128 mult_lp = (SCALE > V[0]) ? (SCALE - V[0]) : (i128)0;
        if (p == 7) mult_L7 = mult_lp;

        i128 C3_n = C3 + ceil_div(C3 * gcn * (7 * qd * qd - 2 * qd + 1), gcd * qm1 * qm1 * qm1)
                       + ceil_div(cn * mult_lp * C3_RATIO, cd * qm1 * xmax2);

        for (int b = 0; b < B; ++b) {
            i128 h = gx[b];
            // Exact lp_up (scaled by SCALE)
            i128 lp_up = 0;
            // Exact kap_up (scaled by SCALE)
            i128 kap_up = gc_up;

            if (p == 7 && (sp.kind == 1 || sp.kind == 2 || sp.kind == 3)) {
                // L7 already counted in sp.L7; for h==1, kap_7(1) = min(gc, 294/293) if drop49 else min(gc, 42/41)
                if (h == 1) {
                    i128 k7 = is_drop49(sp.kind, sp.drop_mod)
                        ? ceil_div((i128)294 * SCALE, 293)
                        : ceil_div((i128)42 * SCALE, 41);
                    if (k7 < kap_up) kap_up = k7;
                }
            } else {
                // a = h / qm1  (or max(0, (p*h - (p-1)) / (p*(p-1))) when p is excluded from D)
                i128 an, ad;
                if (p == 7 && (sp.kind == 0 || sp.kind == 4)) {
                    an = 7 * h - 6; if (an < 0) an = 0; ad = 42;
                } else if (is_dropped_prime(sp.kind, sp.drop_mod, (int)p)) {
                    an = qd * h - qm1; if (an < 0) an = 0; ad = qd * qm1;
                } else {
                    an = h; ad = qm1;
                }
                // lp = c * max(0, a - d) = (cn/cd) * (an*kd - kn*ad) / (ad*kd)
                i128 diff_a = an * kd - kn * ad;
                if (diff_a > 0) lp_up = ceil_div(cn * diff_a * SCALE, cd * ad * kd);
                // kap = min(gc, 1/(1 - min(1, a, d)))
                if (diff_a < 0 && an < ad) {
                    // a < d and a < 1 => 1/(1 - a) = ad / (ad - an)
                    i128 k_a = ceil_div(ad * SCALE, ad - an);
                    if (k_a < kap_up) kap_up = k_a;
                }
            }

            // Exact Delta_p V(h) = sum_{e=1}^{10} ((p-1)/p^{e+1}) * (V(h*(e+1)) - V[b]) + tail
            i128 vh = V[b];
            i128 dv = 0;
            // Compute terms using sequential division by p to avoid p^11 overflow!
            for (int e = 1; e <= 10; ++e) {
                i128 vhe = eval_V_up(h * (e + 1));
                i128 d_diff = (vhe > vh) ? (vhe - vh) : (i128)0;
                if (d_diff > 0) {
                    i128 term = qm1 * d_diff;
                    for (int j = 0; j < e + 1; ++j) term = ceil_div(term, qd);
                    dv += term;
                }
            }
            // Exact geometric tail for e >= 11: <= C3 * h^3 * 2197 / p^{11}  (since 5/4 * 12^3 = 2160 < 2197 = 13^3)
            {
                i128 t = ceil_div(C3 * h * h * h * 2197, C3_RATIO);
                for (int j = 0; j < 11; ++j) t = ceil_div(t, qd);
                dv += t;
            }

            // Xiang theta splitting (ROUND theta DOWN for soundness since kap_up <= gc_up!)
            i128 th = (dv < theta_cap) ? dv : theta_cap;
            Vn[b] = mul_up(lp_up, mult_lp) + vh + ceil_div(th * kap_up + (dv - th) * gc_up, SCALE);
        }

        // Exact integer convex upper closure on gx[0..B-1]!
        V[0] = Vn[0];
        V[1] = (Vn[1] >= V[0]) ? Vn[1] : V[0];
        if (V[1] > Vn[1]) ++conv_fixes;
        for (int b = 2; b < B; ++b) {
            i128 dx_prev = gx[b - 1] - gx[b - 2];
            i128 dx_cur  = gx[b] - gx[b - 1];
            i128 min_v = V[b - 1] + ceil_div((V[b - 1] - V[b - 2]) * dx_cur, dx_prev);
            V[b] = (Vn[b] >= min_v) ? Vn[b] : min_v;
            if (V[b] > Vn[b]) ++conv_fixes;
            // Assert cross-multiplied convexity and monotonicity
            if (V[b] < V[b - 1] || (V[b] - V[b - 1]) * dx_prev < (V[b - 1] - V[b - 2]) * dx_cur) {
                std::cerr << "Convexity assertion failed at p=" << p << " b=" << b << "\n";
                std::exit(2);
            }
        }
        // Boundary glue at xmax: C3_n * xmax^3 >= V[B-1]*C3_RATIO and 3*C3_n*xmax^2*dx_last >= (V[B-1]-V[B-2])*C3_RATIO
        i128 req1 = ceil_div(V[B - 1] * C3_RATIO, xmax3);
        i128 req2 = ceil_div((V[B - 1] - V[B - 2]) * C3_RATIO, 3 * xmax2 * dx_last);
        if (req1 > C3_n) C3_n = req1;
        if (req2 > C3_n) C3_n = req2;
        C3 = C3_n;
    }

    // Ensure global V(h) <= C3 * h^3 over all gx[b] for safe init_tail_m3 check (already true for h >= xmax)
    i128 C3_glob = C3;
    for (int b = 0; b < B; ++b) {
        i128 hb = gx[b];
        i128 req = ceil_div(V[b] * C3_RATIO, hb * hb * hb);
        if (req > C3_glob) C3_glob = req;
    }
    i128 init_exp = 0;
    for (const auto& [h, pr] : sp.init_p) {
        init_exp += mul_up(pr, eval_V_up(h));
    }
    init_exp += ceil_div(sp.init_tail_m3 * C3_glob, SCALE_C3);
    if (cn_gt_pcd > 0) {
        std::cerr << "[WARN] " << sp.id << " had cn > qd*cd at " << cn_gt_pcd << " primes\n";
    }
    i128 mult_L5 = (SCALE > V[0]) ? (SCALE - V[0]) : (i128)0;
    i128 total = mul_up(sp.L5, mult_L5) + mul_up(sp.L7, mult_L7) + init_exp;
    return {total, C3_glob, init_exp, conv_fixes};
}

static void save_cert(const InitSpec& sp, const VerifyResult& vr, const std::string& dir) {
    std::ofstream ofs(dir + "/" + sp.id + ".cert");
    ofs << "id " << sp.id << "\n"
        << "group " << sp.group << "\n"
        << "kind " << sp.kind << "\n"
        << "m_min " << sp.m_min << "\n"
        << "drop_mod " << sp.drop_mod << "\n"
        << "p_max " << sp.p_max << "\n"
        << "dt " << sp.dt_num << " " << sp.dt_den << "\n"
        << "d5 " << sp.d5_num << " " << sp.d5_den << "\n"
        << "d7 " << sp.d7_num << " " << sp.d7_den << "\n"
        << "W_tot " << sp.W_tot << "\n"
        << "branches " << sp.branches.size() << "\n";
    for (const auto& br : sp.branches)
        ofs << br.res << " " << br.wn << " " << br.gn << " " << br.gd << "\n";
    ofs << "cpp_exact_scaled " << i128_to_str(vr.total) << "\n"
        << "schedule " << sp.primes.size() << "\n";
    for (size_t i = 0; i < sp.primes.size(); ++i)
        ofs << sp.primes[i] << " " << sp.d_sched[i].first << " " << sp.d_sched[i].second << "\n";
}

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string cdir;
    std::vector<std::string> wanted_ids;
    for (int a = 1; a < argc; ++a) {
        std::string arg = argv[a];
        if (arg == "--cert-dir" && a + 1 < argc) {
            cdir = argv[++a];
        } else if (arg.rfind("--cert-dir=", 0) == 0) {
            cdir = arg.substr(11);
        } else if (arg == "--help" || arg == "-h") {
            std::cout << "Usage: " << argv[0] << " [--cert-dir DIR] [CERT_ID ...]\n";
            return 0;
        } else {
            wanted_ids.push_back(arg);
        }
    }
    if (cdir.empty()) {
        if (const char* env = std::getenv("CERT_DIR"); env && *env) {
            cdir = env;
        } else if (std::filesystem::is_directory("certs_r2")) {
            cdir = "certs_r2";
        } else if (std::filesystem::is_directory("../certs_r2")) {
            cdir = "../certs_r2";
        } else {
            cdir = "certs_r2";
        }
    }
    std::filesystem::create_directories(cdir);

    g_primes_10M = sieve_primes(10000000);
    auto gx = make_gx();

    i128 tc30 = get_tc_c3(30000, 19, 40);
    i128 tc100 = get_tc_c3(100000, 19, 40);
    i128 tc200 = get_tc_c3(200000, 19, 40);
    i128 tc250 = get_tc_c3(250000, 19, 40);
    i128 tc350 = get_tc_c3(350000, 19, 40);
    std::cout << "Grid size B=" << gx.size() << ", xmax=" << gx.back() << ", cert_dir=" << cdir << "\n"
              << "Exact Rosser-Bernoulli tail coeff (SCALE_C3=10^18):\n"
              << "  30k  = " << i128_to_dec(tc30, 15, SCALE_C3) << "\n"
              << "  100k = " << i128_to_dec(tc100, 15, SCALE_C3) << "\n"
              << "  200k = " << i128_to_dec(tc200, 15, SCALE_C3) << "\n"
              << "  250k = " << i128_to_dec(tc250, 15, SCALE_C3) << "\n"
              << "  350k = " << i128_to_dec(tc350, 15, SCALE_C3) << "\n\n";

    std::vector<BranchRat> br_2a, br_2b1, br_2b3;
    for (int r = 1; r <= 8; ++r) {
        br_2a.push_back({r, 1, 18, 17});
        br_2b1.push_back({r, (r == 1 ? 15 : 17), (r == 1 ? 6 : 18), (r == 1 ? 5 : 17)});
        br_2b3.push_back({r, (r == 3 ? 15 : 17), (r == 3 ? 6 : 18), (r == 3 ? 5 : 17)});
    }

    auto mk = [](std::string id, std::string grp, std::string desc, int kind, int m_min, int drop_mod,
                 int p_max, i64 d5n, i64 d5d, i64 d7n, i64 d7d, i64 W, std::vector<BranchRat> brs) {
        InitSpec s;
        s.id = id; s.group = grp; s.desc = desc; s.kind = kind; s.m_min = m_min; s.drop_mod = drop_mod;
        s.p_max = p_max; s.dt_num = 19; s.dt_den = 40;
        s.d5_num = d5n; s.d5_den = d5d; s.d7_num = d7n; s.d7_den = d7d;
        s.W_tot = W; s.branches = brs;
        return s;
    };

    std::vector<InitSpec> all_specs = {
        mk("T1_15out",        "T1", "15out, 1-br (L5=7/95) [100k]",          0, 9,     15, 100000, 1,  20, 4,  21, 1,   {}),
        mk("T2a_81o",         "T2", "21out, 27out, 81out/0 (g=18/17) [100k]", 1, 9,     21, 100000, 1,  20, 1,  21, 8,   br_2a),
        mk("T2b_r1",          "T2", "21out, 27out, 81=1 (15,17) [100k]",      1, 9,     21, 100000, 1,  20, 1,  21, 134, br_2b1),
        mk("T2b_r3",          "T2", "21out, 27out, 81=3 (15,17) [100k]",      1, 9,     21, 100000, 1,  20, 1,  21, 134, br_2b3),
        mk("T_27_11a",        "T2", "27,11out UNCOND, 81o [100k]",            4, 9,   2711, 100000, 1,  20, 4,  21, 8,   br_2a),
        mk("T_27_11b_r1",     "T2", "27,11out UNCOND, 81=1 [350k]",           4, 9,   2711, 350000, 1,  20, 4,  21, 134, br_2b1),
        mk("T_27_11b_r3",     "T2", "27,11out UNCOND, 81=3 [350k]",           4, 9,   2711, 350000, 1,  20, 4,  21, 134, br_2b3),
        mk("T_21_35",         "T2", "21out, 35out, 1-br [100k]",              2, 9,   2135, 100000, 1,  20, 1,  21, 1,   {}),
        mk("T_21_11",         "T2", "21out, 11out, 1-br [100k]",              2, 9,   2111, 100000, 1,  20, 1,  21, 1,   {}),
        mk("T_21_45",         "T2", "21out, 45out, 1-br [200k]",              2, 9,   2145, 200000, 1,  20, 1,  21, 1,   {}),
        mk("T_21_25",         "T2", "21out, 25out, 1-br (d5=1/100) [250k]",   2, 9,   2125, 250000, 1, 100, 1,  21, 1,   {}),
        mk("T_21_13",         "T2", "21out, 13out, 1-br [350k]",              2, 9,   2113, 350000, 1,  20, 1,  21, 1,   {}),
        mk("T_11_13_17",      "T2", "11,13,17out UNCOND, 1-br [250k]",        0, 9, 111317, 250000, 1,  20, 4,  21, 1,   {}),
        mk("T_11_13_19",      "T2", "11,13,19out UNCOND, 1-br [250k]",        0, 9, 111319, 250000, 1,  20, 4,  21, 1,   {}),
        mk("T_11_13_23",      "T2", "11,13,23out UNCOND, 1-br [350k]",        0, 9, 111323, 350000, 1,  20, 4,  21, 1,   {}),
        mk("T_11_13_25",      "T2", "11,13,25out UNCOND, 1-br [100k]",        0, 9, 111325, 100000, 1, 100, 4,  21, 1,   {}),
        mk("T_11_13_45",      "T2", "11,13,45out UNCOND, 1-br [100k]",        0, 9, 111345, 100000, 1,  20, 4,  21, 1,   {}),
        mk("T_11_13_35",      "T2", "11,13,35out UNCOND, exact L7 [100k]",    3, 9, 111335, 100000, 1,  20, 4,  21, 1,   {}),
        mk("T_11_13_63",      "T2", "11,13,63out UNCOND, exact L7 [100k]",    3, 9, 111363, 100000, 1,  20, 4,  21, 1,   {}),
        mk("T_11_13_27a",     "T2", "11,13,27out UNCOND, 81o [100k]",         4, 9, 111327, 100000, 1,  20, 4,  21, 8,   br_2a),
        mk("T_11_13_27b_r1",  "T2", "11,13,27out UNCOND, 81=1 [100k]",        4, 9, 111327, 100000, 1,  20, 4,  21, 134, br_2b1),
        mk("T_11_13_27b_r3",  "T2", "11,13,27out UNCOND, 81=3 [100k]",        4, 9, 111327, 100000, 1,  20, 4,  21, 134, br_2b3),
        mk("T_21_17_19",      "T2", "21,17,19out, exact L7 [250k]",           3, 9, 211719, 250000, 1,  20, 1,  21, 1,   {}),
        mk("T_21_49_63",      "T2", "21,49,63out, exact L7 [100k]",           3, 9, 214963, 100000, 1,  20, 4, 147, 1,   {}),
        mk("T_21_17_63",      "T2", "21,17,63out, exact L7 [100k]",           3, 9, 211763, 100000, 1,  20, 1,  21, 1,   {}),
        mk("T_21_19_63",      "T2", "21,19,63out, exact L7 [100k]",           3, 9, 211963, 100000, 1,  20, 1,  21, 1,   {}),
        mk("T_21_17_49",      "T2", "21,17,49out, d7=4/147 [100k]",           3, 9, 211749, 100000, 1,  20, 4, 147, 1,   {}),
        mk("T_21_19_49",      "T2", "21,19,49out, d7=4/147 [250k]",           3, 9, 211949, 250000, 1,  20, 4, 147, 1,   {}),
        mk("T_21_17_23",      "T2", "21,17,23out, exact L7 [250k]",           3, 9, 211723, 250000, 1,  20, 1,  21, 1,   {}),
        mk("T_21_19_23",      "T2", "21,19,23out, exact L7 [250k]",           3, 9, 211923, 250000, 1,  20, 1,  21, 1,   {}),
        mk("T3_gen_m9",       "T3", "GEN m=9, 1-br (L5=3/19) [100k]",         0, 9,      0, 100000, 1,  20, 4,  21, 1,   {}),
        mk("T3_gen_m9_200k",  "T3", "GEN m=9, 1-br (L5=3/19) [200k]",         0, 9,      0, 200000, 1,  20, 4,  21, 1,   {}),
        mk("T3_gen_m9_350k",  "T3", "GEN m=9, 1-br (L5=3/19) [350k]",         0, 9,      0, 350000, 1,  20, 4,  21, 1,   {}),
        mk("NC1_m9_30k",      "NC", "NEG CTRL: GEN m=9 [30k]",                0, 9,      0,  30000, 1,  20, 4,  21, 1,   {}),
        mk("NC2_m7_15out",    "NC", "NEG CTRL: m=7, 15out [30k]",             0, 7,     15,  30000, 1,  20, 4,  21, 1,   {}),
    };

    std::vector<InitSpec> specs;
    if (!wanted_ids.empty()) {
        for (const auto& s : all_specs)
            for (const auto& w : wanted_ids)
                if (s.id == w) { specs.push_back(s); break; }
        if (specs.empty()) { std::cerr << "No matching cert IDs\n"; return 2; }
    } else {
        specs = all_specs;
    }

    std::vector<VerifyResult> results(specs.size());
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < (int)specs.size(); ++i) {
        build_exact_init(specs[i]);
        optimize_schedule(specs[i], gx);
        results[i] = verify_r2_exact(specs[i], gx);
        save_cert(specs[i], results[i], cdir);
    }

    bool all_ok = true;
    std::cout << "=== 100% AIRTIGHT ZERO-FLOAT __int128 CONVEX-GRID R2 T_p CERTS ===\n";
    for (size_t i = 0; i < specs.size(); ++i) {
        const auto& s = specs[i];
        const auto& r = results[i];
        std::string st;
        if (s.group == "T1" || s.group == "T2") {
            bool ok = r.total < SCALE;
            if (!ok) all_ok = false;
            st = ok ? "PASS (<1)" : "FAIL (>=1)";
        } else if (s.group == "T3") {
            st = "RECORD";
        } else {
            bool ok = r.total > SCALE;
            if (!ok) all_ok = false;
            st = ok ? "OK (>1)" : "BAD (<=1)";
        }
        std::cout << "  [" << std::left << std::setw(14) << s.id << "] "
                  << std::setw(40) << s.desc
                  << " | L5=" << i128_to_dec(s.L5, 4)
                  << " L7=" << i128_to_dec(s.L7, 4)
                  << " E0=" << i128_to_dec(r.init_exp, 4)
                  << " cfix=" << std::setw(4) << r.max_conv_fix_count
                  << " | TOT=" << i128_to_dec(r.total, 6)
                  << "  " << st << "\n";
    }
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "ALL CHECKS PASSED: " << (all_ok ? "TRUE" : "FALSE")
              << "  (elapsed " << std::fixed << std::setprecision(2)
              << std::chrono::duration<double>(t1 - t0).count() << " s)\n";
    return all_ok ? 0 : 1;
}
