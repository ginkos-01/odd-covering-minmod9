#!/usr/bin/env python3
"""
verify_r2_exact.py
Completely independent ZERO-FLOAT arbitrary-precision Python integer verifier
for convex-grid R2 T_p + D_3^* certificates (certs_r2/*.cert).

Uses ONLY Python int arithmetic (zero float, zero math, zero `/`, only `//`).
Checks:
  1. Prime list matches [7, p_max] exactly; all thresholds satisfy 0 < kn < kd.
  2. Rosser prerequisite p_N > 13*N at N = pi(10^7) = 664579 and tail growth bound.
  3. Exact cross-multiplied convexity and monotonicity at EVERY prime and EVERY grid node.
  4. Exact boundary glue to C3 * h^3 at xmax.
  5. Exact bit-for-bit match (diff == 0) with cert_r2_exact.cpp.
  6. All T1/T2 certs strictly < SCALE; all NC certs strictly > SCALE.
"""

import glob
import multiprocessing as mp
import os
import sys
import time

SCALE = 10 ** 12
SCALE_C3 = 10 ** 18
C3_RATIO = 10 ** 6


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def ceil_div(num: int, den: int) -> int:
    require(den > 0, f"ceil_div bad denominator: {den}")
    if num <= 0:
        return 0
    return (num + den - 1) // den


def floor_div(num: int, den: int) -> int:
    require(den > 0, f"floor_div bad denominator: {den}")
    if num <= 0:
        return 0
    return num // den


def mul_up(a: int, b: int) -> int:
    return ceil_div(a * b, SCALE)


def fmt_dec(x: int, dp: int = 6, sc: int = SCALE) -> str:
    sign = "-" if x < 0 else ""
    if x < 0:
        x = -x
    whole, frac = divmod(x, sc)
    digits = 12 if sc == SCALE else 18
    fs = str(frac).zfill(digits)[:dp]
    return f"{sign}{whole}.{fs}"


def sieve_primes(limit: int):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    i = 2
    while i * i <= limit:
        if sieve[i]:
            start = i * i
            sieve[start : limit + 1 : i] = b"\x00" * ((limit - start) // i + 1)
        i += 1
    return [n for n in range(2, limit + 1) if sieve[n]]


def make_gx():
    gx = list(range(1, 513))
    cur = 513
    while cur < 10_000_000:
        gx.append(cur)
        cur = (cur * 103 + 99) // 100
    gx.append(cur)
    return gx


def exact_tail_coeff_c3(primes_10m, p_max: int, dt_num: int, dt_den: int) -> int:
    N = len(primes_10m)
    p_last = primes_10m[-1]
    require(p_last > 13 * N, f"Rosser check failed: {p_last} <= {13 * N}")
    c_num = dt_den
    c_den = dt_den - dt_num
    factor = ceil_div(c_num * 4 * dt_den * dt_den * SCALE_C3, c_den * 27 * dt_num * dt_num)
    require(
        14 * (p_last - 1) * (p_last - 1) * c_den >= c_num * (7 * p_last * p_last - 2 * p_last + 1),
        f"Tail growth inequality failed at p_last={p_last}",
    )

    E3 = SCALE_C3
    sum_raw = 0
    for p in primes_10m:
        if p <= p_max:
            continue
        pm1 = p - 1
        pm1_3 = pm1 * pm1 * pm1
        sum_raw += ceil_div(factor * E3, pm1_3)
        poly = 7 * p * p - 2 * p + 1
        E3 += ceil_div(E3 * c_num * poly, c_den * pm1_3)
    s = ceil_div(sum_raw, SCALE_C3)
    rem = ceil_div(factor * E3, SCALE_C3 * 1440 * N * N)
    return s + rem


def exact_geom_m3(q: int, gn: int, gd: int) -> int:
    qm1 = q - 1
    return SCALE + ceil_div(gn * (7 * q * q - 2 * q + 1) * SCALE, gd * qm1 * qm1 * qm1)


def exact_geom_tail_m3(q: int, gn: int, gd: int, md: int) -> int:
    qm1 = q - 1
    d1 = md + 1
    require(2 * (d1 + 1) ** 3 <= q * d1 ** 3, f"Geom tail ratio failed for q={q}, md={md}")
    return ceil_div(2 * gn * qm1 * (d1 ** 3) * SCALE, gd * (q ** (md + 1)))


def parse_cert(path: str):
    data = {}
    with open(path, "r") as f:
        tokens = f.read().split()
    it = iter(tokens)
    for key in it:
        if key in ("id", "group"):
            data[key] = next(it)
        elif key in ("kind", "m_min", "drop_mod", "p_max", "W_tot", "cpp_exact_scaled"):
            data[key] = int(next(it))
        elif key in ("dt", "d5", "d7"):
            data[key] = (int(next(it)), int(next(it)))
        elif key == "branches":
            k = int(next(it))
            data["branches"] = [
                (int(next(it)), int(next(it)), int(next(it)), int(next(it)))
                for _ in range(k)
            ]
        elif key == "schedule":
            k = int(next(it))
            data["schedule"] = [
                (int(next(it)), int(next(it)), int(next(it)))
                for _ in range(k)
            ]
        else:
            raise ValueError(f"Unknown key {key} in {path}")
    return data


def build_exact_init(cert):
    kind = cert["kind"]
    m_min = cert["m_min"]
    drop_mod = cert["drop_mod"]
    d5n, d5d = cert["d5"]
    d7n, d7d = cert["d7"]
    g5n, g5d = d5d, d5d - d5n
    g7n, g7d = d7d, d7d - d7n

    M5_MAX = 10
    p5 = [0] * (M5_MAX + 1)
    p5[1] = ceil_div((5 * g5d - g5n) * SCALE, 5 * g5d)
    pq5 = 25
    for d in range(2, M5_MAX + 1):
        p5[d] = ceil_div(4 * g5n * SCALE, g5d * pq5)
        pq5 *= 5
    m3_5 = exact_geom_m3(5, g5n, g5d)
    tail_m3_5 = exact_geom_tail_m3(5, g5n, g5d, M5_MAX)

    if kind == 0 or kind == 2 or kind == 3:
        M3_MAX = 16
        p3 = [0] * (M3_MAX + 1)
        p3[1] = ceil_div((3 * 5 - 6) * SCALE, 3 * 5)
        pq3 = 9
        for d in range(2, M3_MAX + 1):
            p3[d] = ceil_div(6 * 2 * SCALE, 5 * pq3)
            pq3 *= 3
        m3_3 = exact_geom_m3(3, 6, 5)
        tail_m3_3 = exact_geom_tail_m3(3, 6, 5, M3_MAX)
        if kind == 0:
            if m_min == 9 and drop_mod == 15:
                L5 = ceil_div(7 * SCALE, 95)
            elif m_min == 9 and drop_mod in (0, 111317, 111319, 111323):
                L5 = ceil_div(3 * SCALE, 19)
            elif m_min == 9 and drop_mod == 111325:
                L5 = ceil_div(5 * SCALE, 33)
            elif m_min == 9 and drop_mod == 111345:
                L5 = ceil_div(37 * SCALE, 285)
            elif m_min == 7 and drop_mod == 15:
                L5 = ceil_div(3 * SCALE, 10)
            else:
                raise ValueError("Unknown kind=0 spec")
            L7 = 0
        elif kind == 2:
            if drop_mod == 2135:
                L5 = ceil_div(3 * SCALE, 19)
                L7 = ceil_div(293 * SCALE, 3800)
            elif drop_mod in (2111, 2113):
                L5 = ceil_div(3 * SCALE, 19)
                L7 = ceil_div(413 * SCALE, 3800)
            elif drop_mod == 2145:
                L5 = ceil_div(37 * SCALE, 285)
                L7 = ceil_div(413 * SCALE, 3800)
            elif drop_mod == 2125:
                L5 = ceil_div(5 * SCALE, 33)
                L7 = ceil_div(2093 * SCALE, 19800)
            else:
                raise ValueError(f"Unknown kind=2 drop_mod={drop_mod}")
        else:
            L5 = ceil_div(3 * SCALE, 19)
            drop21 = drop_mod not in (111335, 111363)
            drop35 = (drop_mod == 111335)
            drop49 = drop_mod in (214963, 211749, 211949)
            drop63 = drop_mod in (214963, 211763, 111363, 211963)
            c7n, c7d = d7d, d7d - d7n

            def pp294(s294: int) -> int:
                num = s294 * d7d - 294 * d7n
                return num if num > 0 else 0

            T5MAX = 10
            pt5n = [0] * (T5MAX + 1)
            pt5d = [0] * (T5MAX + 1)
            pt5n[0] = 5 * g5d - g5n
            pt5d[0] = 5 * g5d
            p5w = 25
            for t5 in range(1, T5MAX + 1):
                pt5n[t5] = 4 * g5n
                pt5d[t5] = g5d * p5w
                p5w *= 5
            pt5_tn = g5n
            pt5_td = g5d * (p5w // 5)
            acc = 0
            p3_15 = 3 ** 15
            for t5 in range(T5MAX + 1):
                b0 = (1 if drop49 else 7) + (0 if t5 == 0 else ((7 if drop35 else 49) + 49 * (t5 - 1)))
                c0 = (7 if drop21 else 49) + 49 * t5
                c9 = (7 if drop63 else 49) + 49 * t5
                ck = 49 * (t5 + 1)
                x0 = pp294(b0)
                if x0 > 0:
                    acc += ceil_div(x0 * pt5n[t5] * SCALE, 294 * d7d * pt5d[t5])
                x1 = pp294(b0 + c0) - pp294(b0)
                if x1 > 0:
                    acc += ceil_div(2 * x1 * pt5n[t5] * SCALE, 5 * 294 * d7d * pt5d[t5])
                x2 = pp294(b0 + c0 + c9) - pp294(b0 + c0)
                if x2 > 0:
                    acc += ceil_div(2 * x2 * pt5n[t5] * SCALE, 15 * 294 * d7d * pt5d[t5])
                p3p = 9
                for j in range(1, 15):
                    s_hi = b0 + c0 + c9 + j * ck
                    xj = pp294(s_hi) - pp294(s_hi - ck)
                    if xj > 0:
                        acc += ceil_div(2 * xj * pt5n[t5] * SCALE, 5 * p3p * 294 * d7d * pt5d[t5])
                    p3p *= 3
                acc += ceil_div((t5 + 1) * pt5n[t5] * SCALE, 30 * p3_15 * pt5d[t5])
            acc += ceil_div(4 * pt5_tn * SCALE, pt5_td)
            L7 = ceil_div(c7n * acc, c7d)
        mp_init = {}
        for d3 in range(1, M3_MAX + 1):
            for d5 in range(1, M5_MAX + 1):
                h = d3 * d5
                mp_init[h] = mp_init.get(h, 0) + mul_up(p3[d3], p5[d5])
        init_tail_m3 = mul_up(tail_m3_3, m3_5) + mul_up(m3_3, tail_m3_5)
        return L5, L7, sorted(mp_init.items()), init_tail_m3

    # kind == 1: Mod-9 D3* + exact non-nested L5, L7
    W = cert["W_tot"]
    brs = cert["branches"]
    require(sum(b[1] for b in brs) == W, f"Branch weight sum mismatch in {cert['id']}")
    max_w_a1 = max(sum(b[1] for b in brs if b[0] % 3 == a1) for a1 in range(3))
    max_w_a2 = max(b[1] for b in brs)
    max_wg = max(ceil_div(b[1] * b[2] * SCALE, W * b[3]) for b in brs)
    p1s = ceil_div(max_w_a1 * SCALE, W)
    p2s = ceil_div(max_w_a2 * SCALE, W)
    p1s_lo = floor_div(max_w_a1 * SCALE, W)
    p2s_lo = floor_div(max_w_a2 * SCALE, W)

    mwg_n, mwg_d = 0, 1
    for _r, wn, gn, gd in brs:
        nr, dr = wn * gn, W * gd
        if nr * mwg_d > mwg_n * dr:
            mwg_n, mwg_d = nr, dr

    M3_MAX = 16
    p3 = [0] * (M3_MAX + 1)
    p3[1] = SCALE - p1s_lo
    p3[2] = p1s - p2s_lo
    p3[3] = p2s - floor_div(mwg_n * SCALE, 3 * mwg_d)
    pq3 = 9
    for k in range(4, M3_MAX + 1):
        p3[k] = ceil_div(mwg_n * 2 * SCALE, mwg_d * pq3)
        pq3 *= 3
    m3_3 = SCALE + 7 * p1s + 19 * p2s + ceil_div(mwg_n * 59 * SCALE, 4 * mwg_d)
    d1 = M3_MAX + 1
    tail_m3_3 = ceil_div(4 * mwg_n * (d1 ** 3) * SCALE, mwg_d * (3 ** (M3_MAX - 1)))

    # L5
    c5n, c5d = d5d, d5d - d5n
    def pp20(s20: int) -> int:
        n = s20 * d5d - 20 * d5n
        return n if n > 0 else 0

    L5 = 0
    for a1 in range(3):
        for a2 in range(1, 9):
            acc = 0
            for res, wn, gn, gd in brs:
                s20 = 1 + (5 if res % 3 == a1 else 0) + (5 if res == a2 else 0)
                x = pp20(s20)
                if x > 0:
                    acc += ceil_div(wn * x * SCALE, W * 20 * d5d)
            p3p = 3
            for t in range(1, 17):
                bt = 0
                for res, wn, gn, gd in brs:
                    s20 = 1 + (5 if res % 3 == a1 else 0) + (5 if res == a2 else 0)
                    diff = pp20(s20 + 5 * t) - pp20(s20 + 5 * (t - 1))
                    if diff > 0:
                        val = ceil_div(wn * gn * diff * SCALE, W * gd * 20 * d5d)
                        if val > bt:
                            bt = val
                if bt > 0:
                    acc += ceil_div(bt, p3p)
                p3p *= 3
            acc += ceil_div(max_wg, 8 * (3 ** 16))
            v = ceil_div(c5n * acc, c5d)
            if v > L5:
                L5 = v

    if kind == 1:
        # L7
        c7n, c7d = d7d, d7d - d7n
        def pp42(s42: int) -> int:
            n = s42 * d7d - 42 * d7n
            return n if n > 0 else 0

        T5MAX, T3MAX = 14, 16
        pt5 = [(5 * g5d - g5n, 5 * g5d)]
        p5w = 25
        for _t5 in range(1, T5MAX + 1):
            pt5.append((4 * g5n, g5d * p5w))
            p5w *= 5
        pt5_tn, pt5_td = g5n, g5d * (p5w // 5)

        L7 = 0
        for a1 in range(3):
            for a2 in range(1, 9):
                bm1 = sum(ceil_div(wn * (1 + (1 if res % 3 == a1 else 0) + (1 if res == a2 else 0)) * SCALE, W)
                          for res, wn, gn, gd in brs)
                m1_v = bm1 + ceil_div(max_wg, 2)
                acc = 0
                for t5 in range(T5MAX + 1):
                    mult = 7 * (t5 + 1)
                    pn, pd_ = pt5[t5]
                    for res, wn, gn, gd in brs:
                        s42 = 1 + 7 * t5 + ((1 + 7 * t5) if res % 3 == a1 else 0) + (mult if res == a2 else 0)
                        x = pp42(s42)
                        if x > 0:
                            acc += ceil_div(wn * pn * x * SCALE, W * pd_ * 42 * d7d)
                    p3p = 3
                    for t in range(1, T3MAX + 1):
                        bt = 0
                        for res, wn, gn, gd in brs:
                            s42 = 1 + 7 * t5 + ((1 + 7 * t5) if res % 3 == a1 else 0) + (mult if res == a2 else 0)
                            diff = pp42(s42 + mult * t) - pp42(s42 + mult * (t - 1))
                            if diff > 0:
                                val = ceil_div(wn * gn * diff * SCALE, W * gd * 42 * d7d)
                                if val > bt:
                                    bt = val
                        if bt > 0:
                            acc += ceil_div(bt * pn, p3p * pd_)
                        p3p *= 3
                    acc += ceil_div(max_wg * (t5 + 1) * pn, 12 * (3 ** T3MAX) * pd_)
                acc += ceil_div(3 * m1_v * pt5_tn, pt5_td)
                v = ceil_div(c7n * acc, c7d)
                if v > L7:
                    L7 = v
    else:
        L7 = 0

    mp_init = {}
    for d3 in range(1, M3_MAX + 1):
        for d5 in range(1, M5_MAX + 1):
            h = d3 * d5
            mp_init[h] = mp_init.get(h, 0) + mul_up(p3[d3], p5[d5])
    init_tail_m3 = mul_up(tail_m3_3, m3_5) + mul_up(m3_3, tail_m3_5)
    return L5, L7, sorted(mp_init.items()), init_tail_m3


_G_PRIMES_10M = None
_G_TC_CACHE = None
_G_GX = None


def _verify_one(path: str):
    cert = parse_cert(path)
    cid = cert["id"]
    grp = cert["group"]
    kind = cert["kind"]
    drop_mod = cert["drop_mod"]
    p_max = cert["p_max"]
    sched = cert["schedule"]

    # Check prime list matches [7, p_max]
    expected_primes = [p for p in _G_PRIMES_10M if 7 <= p <= p_max]
    require(len(sched) == len(expected_primes), f"Schedule length mismatch in {cid}")
    for (p, kn, kd), ep in zip(sched, expected_primes):
        require(p == ep and 0 < kn < kd, f"Bad entry {(p, kn, kd)} in {cid}")

    gx = _G_GX
    B = len(gx)
    xmax = gx[-1]
    xmax2 = xmax * xmax
    xmax3 = xmax2 * xmax
    dx_last = gx[-1] - gx[-2]

    L5, L7, init_p, init_tail_m3 = build_exact_init(cert)
    C3 = _G_TC_CACHE[(p_max, cert["dt"][0], cert["dt"][1])]
    V = [ceil_div(C3 * (h ** 3), C3_RATIO) for h in gx]

    # Precompute bisect helper using integer binary search (zero imports)
    def eval_V_up(h: int) -> int:
        if h <= 512:
            return V[h - 1]
        if h >= xmax:
            return ceil_div(C3 * h * h * h, C3_RATIO)
        lo, hi = 512, B - 1
        while lo < hi:
            mid = (lo + hi) >> 1
            if gx[mid] < h:
                lo = mid + 1
            else:
                hi = mid
        if gx[lo] == h:
            return V[lo]
        x0, x1 = gx[lo - 1], gx[lo]
        return V[lo - 1] + ceil_div((V[lo] - V[lo - 1]) * (h - x0), x1 - x0)

    # Precompute bit-identical interpolation metadata for (b, e), e=1..10
    # Split into zero-branch lists (t0, t1, t2) with precomputed pe_idx = e + 2.
    t0_ops = []
    t1_ops = []
    t2_ops = []
    dx_arr = [gx[i] - gx[i - 1] for i in range(1, B)]
    for b in range(B):
        h = gx[b]
        for e in range(1, 11):
            he = h * (e + 1)
            pe_idx = e + 1
            if he <= 512:
                t0_ops.append((b, he - 1, pe_idx))
            elif he >= xmax:
                t2_ops.append((b, he * he * he, pe_idx))
            else:
                lo, hi = 512, B - 1
                while lo < hi:
                    mid = (lo + hi) >> 1
                    if gx[mid] < he:
                        lo = mid + 1
                    else:
                        hi = mid
                if gx[lo] == he:
                    t0_ops.append((b, lo, pe_idx))
                else:
                    x0 = gx[lo - 1]
                    t1_ops.append((b, lo - 1, he - x0, gx[lo] - x0, pe_idx))
    h3_arr = [h * h * h for h in gx]

    k42_41 = ceil_div(42 * SCALE, 41)
    mult_L7 = SCALE
    for p, kn, kd in reversed(sched):
        qm1 = p - 1
        cn, cd = kd, kd - kn
        gcn, gcd = (p, 1) if p * cd < cn else (cn, cd)
        gc_up = ceil_div(gcn * SCALE, gcd)
        theta_cap = floor_div(gcd * SCALE, gcn)
        mult_lp = (SCALE - V[0]) if V[0] < SCALE else 0
        if p == 7:
            mult_L7 = mult_lp

        # Precompute p^(e+1) for e=1..10 (exact: repeated ceil_div by p == single ceil_div by p^(e+1))
        ppows = [1] * 12
        for k in range(1, 12):
            ppows[k] = ppows[k - 1] * p
        pp_m1 = [x - 1 for x in ppows]
        p11 = ppows[11]
        p11_m1 = p11 - 1
        c3_2197 = C3 * 2197
        c3_ratio_m1 = C3_RATIO - 1
        scale_m1 = SCALE - 1

        # Precompute per-prime (lp_up, kap_up) flags
        p_is_7_ext = (p == 7 and kind in (1, 2, 3))
        p_is_7_k0 = (p == 7 and kind in (0, 4))
        kap7_1 = ceil_div(294 * SCALE, 293) if (kind == 3 and drop_mod in (214963, 211749, 211949)) else k42_41
        p_is_drop = (
            (kind == 0 and drop_mod == 111317 and p in (11, 13, 17))
            or (kind == 0 and drop_mod == 111319 and p in (11, 13, 19))
            or (kind == 0 and drop_mod == 111323 and p in (11, 13, 23))
            or (kind == 0 and drop_mod in (111325, 111345) and p in (11, 13))
            or (kind == 2 and drop_mod == 2111 and p == 11)
            or (kind == 2 and drop_mod == 2113 and p == 13)
            or (kind == 3 and drop_mod == 211719 and p in (17, 19))
            or (kind == 3 and drop_mod in (211763, 211749) and p == 17)
            or (kind == 3 and drop_mod in (211949, 211963) and p == 19)
            or (kind == 3 and drop_mod == 211723 and p in (17, 23))
            or (kind == 3 and drop_mod == 211923 and p in (19, 23))
            or (kind == 3 and drop_mod in (111335, 111363) and p in (11, 13))
            or (kind == 4 and drop_mod == 111327 and p in (11, 13))
            or (kind == 4 and drop_mod == 2711 and p == 11)
        )
        cn_scale = cn * SCALE
        cd_kd = cd * kd
        c_ad_kd = cd * qm1 * kd

        C3_n = (
            C3
            + ceil_div(C3 * gcn * (7 * p * p - 2 * p + 1), gcd * qm1 * qm1 * qm1)
            + ceil_div(cn * mult_lp * C3_RATIO, cd * qm1 * xmax2)
        )

        # Zero-branch accumulation of dv_arr[0..B-1]
        dv_arr = [0] * B
        for b, i0, pe_idx in t0_ops:
            d_diff = V[i0] - V[b]
            if d_diff > 0:
                dv_arr[b] += (qm1 * d_diff + pp_m1[pe_idx]) // ppows[pe_idx]
        for b, i0, num_dx, den_dx, pe_idx in t1_ops:
            vi = V[i0]
            t_dx = (V[i0 + 1] - vi) * num_dx
            vhe = vi + ((t_dx + den_dx - 1) // den_dx if t_dx > 0 else 0)
            d_diff = vhe - V[b]
            if d_diff > 0:
                dv_arr[b] += (qm1 * d_diff + pp_m1[pe_idx]) // ppows[pe_idx]
        for b, h3_he, pe_idx in t2_ops:
            vhe = (C3 * h3_he + c3_ratio_m1) // C3_RATIO
            d_diff = vhe - V[b]
            if d_diff > 0:
                dv_arr[b] += (qm1 * d_diff + pp_m1[pe_idx]) // ppows[pe_idx]

        Vn = [0] * B
        for b in range(B):
            h = gx[b]
            lp_up = 0
            kap_up = gc_up
            if p_is_7_ext:
                if h == 1 and kap7_1 < kap_up:
                    kap_up = kap7_1
            elif p_is_7_k0:
                an = 7 * h - 6
                if an < 0:
                    an = 0
                ad = 42
                diff_a = an * kd - kn * ad
                if diff_a > 0:
                    lp_up = (cn_scale * diff_a + cd_kd * ad - 1) // (cd_kd * ad)
                elif diff_a < 0 and an < ad:
                    den_k = ad - an
                    k_a = (ad * SCALE + den_k - 1) // den_k
                    if k_a < kap_up:
                        kap_up = k_a
            elif p_is_drop:
                an = p * h - qm1
                if an < 0:
                    an = 0
                ad = p * qm1
                diff_a = an * kd - kn * ad
                if diff_a > 0:
                    lp_up = (cn_scale * diff_a + cd_kd * ad - 1) // (cd_kd * ad)
                elif diff_a < 0 and an < ad:
                    den_k = ad - an
                    k_a = (ad * SCALE + den_k - 1) // den_k
                    if k_a < kap_up:
                        kap_up = k_a
            else:
                diff_a = h * kd - kn * qm1
                if diff_a > 0:
                    lp_up = (cn_scale * diff_a + c_ad_kd - 1) // c_ad_kd
                elif diff_a < 0 and h < qm1:
                    den_k = qm1 - h
                    k_a = (qm1 * SCALE + den_k - 1) // den_k
                    if k_a < kap_up:
                        kap_up = k_a

            vh = V[b]
            dv = dv_arr[b]
            t_num = c3_2197 * h3_arr[b]
            if t_num > 0:
                t = (t_num + c3_ratio_m1) // C3_RATIO
                if t > 0:
                    dv += (t + p11_m1) // p11

            th = dv if dv < theta_cap else theta_cap
            prod_k = th * kap_up + (dv - th) * gc_up
            Vn[b] = mul_up(lp_up, mult_lp) + vh + ((prod_k + scale_m1) // SCALE if prod_k > 0 else 0)

        # Exact integer convex upper closure + cross-multiplied convexity assertions
        V_new = [0] * B
        V_new[0] = Vn[0]
        V_new[1] = Vn[1] if Vn[1] >= V_new[0] else V_new[0]
        for b in range(2, B):
            dx_prev = dx_arr[b - 2]
            dx_cur = dx_arr[b - 1]
            v1 = V_new[b - 1]
            dv_prev = v1 - V_new[b - 2]
            num_m = dv_prev * dx_cur
            min_v = v1 + ((num_m + dx_prev - 1) // dx_prev if num_m > 0 else 0)
            vb = Vn[b] if Vn[b] >= min_v else min_v
            V_new[b] = vb
            require(vb >= v1, f"Monotonicity failed in {cid} at p={p} b={b}")
            require(
                (vb - v1) * dx_prev >= dv_prev * dx_cur,
                f"Convexity failed in {cid} at p={p} b={b}",
            )
        V = V_new

        req1 = ceil_div(V[B - 1] * C3_RATIO, xmax3)
        req2 = ceil_div((V[B - 1] - V[B - 2]) * C3_RATIO, 3 * xmax2 * dx_last)
        if req1 > C3_n:
            C3_n = req1
        if req2 > C3_n:
            C3_n = req2
        C3 = C3_n

    C3_glob = C3
    for b in range(B):
        hb = gx[b]
        req = ceil_div(V[b] * C3_RATIO, hb * hb * hb)
        if req > C3_glob:
            C3_glob = req

    init_exp = 0
    for h, pr in init_p:
        init_exp += mul_up(pr, eval_V_up(h))
    init_exp += ceil_div(init_tail_m3 * C3_glob, SCALE_C3)
    mult_L5 = (SCALE - V[0]) if V[0] < SCALE else 0
    tot = mul_up(L5, mult_L5) + mul_up(L7, mult_L7) + init_exp
    return cid, grp, L5, L7, init_exp, tot, cert["cpp_exact_scaled"]


def resolve_default_cert_dir() -> str:
    env_dir = os.environ.get("CERT_DIR", "")
    if env_dir:
        return env_dir
    if os.path.isdir("certs_r2"):
        return "certs_r2"
    if os.path.isdir("../certs_r2"):
        return "../certs_r2"
    return "certs_r2"


def parse_args(argv):
    cdir = ""
    workers = min(4, os.cpu_count() or 1)
    wanted = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--cert-dir" and i + 1 < len(argv):
            cdir = argv[i + 1]
            i += 2
        elif a.startswith("--cert-dir="):
            cdir = a.split("=", 1)[1]
            i += 1
        elif a in ("-j", "--workers") and i + 1 < len(argv):
            workers = max(1, int(argv[i + 1]))
            i += 2
        elif a.startswith("--workers="):
            workers = max(1, int(a.split("=", 1)[1]))
            i += 1
        elif a in ("-h", "--help"):
            print("Usage: verify_r2_exact.py [--cert-dir DIR] [--workers N] [CERT_ID ...]")
            sys.exit(0)
        else:
            wanted.append(a)
            i += 1
    if not cdir:
        cdir = resolve_default_cert_dir()
    return cdir, workers, wanted


def main():
    t0 = time.monotonic()
    cdir, workers, wanted_list = parse_args(sys.argv[1:])
    primes_10m = sieve_primes(10_000_000)
    gx = make_gx()
    print(
        f"Sieved {len(primes_10m)} primes <= 10^7, grid B={len(gx)}, xmax={gx[-1]}, "
        f"cert_dir={cdir}, workers={workers} ({time.monotonic()-t0:.2f}s)",
        flush=True,
    )

    paths = sorted(glob.glob(os.path.join(cdir, "*.cert")))
    if wanted_list:
        wanted = set(wanted_list)
        paths = [p for p in paths if os.path.splitext(os.path.basename(p))[0] in wanted]
    require(bool(paths), f"No matching .cert files in {cdir}")

    tc_cache = {}
    for path in paths:
        c = parse_cert(path)
        key = (c["p_max"], c["dt"][0], c["dt"][1])
        if key not in tc_cache:
            t_tc = time.monotonic()
            tc_cache[key] = exact_tail_coeff_c3(primes_10m, key[0], key[1], key[2])
            print(f"  Exact tail coeff {key}: {fmt_dec(tc_cache[key], 15, SCALE_C3)} ({time.monotonic()-t_tc:.2f}s)", flush=True)

    global _G_PRIMES_10M, _G_TC_CACHE, _G_GX
    _G_PRIMES_10M = primes_10m
    _G_TC_CACHE = tc_cache
    _G_GX = gx

    if workers == 1 or len(paths) == 1:
        results = [_verify_one(p) for p in paths]
    else:
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=workers) as pool:
            results = pool.map(_verify_one, paths)

    all_ok = True
    for cid, grp, L5, L7, init_exp, tot, cpp_tot in results:
        diff = abs(tot - cpp_tot)
        match = "EXACT" if diff == 0 else f"diff={diff}"
        if diff != 0:
            all_ok = False
        if grp in ("T1", "T2"):
            ok = tot < SCALE
            if not ok:
                all_ok = False
            st = "PASS (<1)" if ok else "FAIL (>=1)"
        elif grp == "T3":
            st = "RECORD"
        else:
            ok = tot > SCALE
            if not ok:
                all_ok = False
            st = "OK (>1)" if ok else "BAD (<=1)"
        print(
            f"  [{cid:14s}] L5={fmt_dec(L5,4)} L7={fmt_dec(L7,4)} E0={fmt_dec(init_exp,4)} "
            f"| PY={fmt_dec(tot,6)} CPP={fmt_dec(cpp_tot,6)} ({match})  {st}",
            flush=True,
        )

    print(f"\nALL CHECKS PASSED: {all_ok}  (elapsed {time.monotonic()-t0:.2f}s)")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
