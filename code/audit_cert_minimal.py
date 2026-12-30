#!/usr/bin/env python3
"""
audit_cert_minimal.py — Minimal textbook auditor for min(D)=9 R2 T_p certs.

Design goals for skeptical human referees:
  * Pure Python integer arithmetic: ZERO float, ZERO math, ZERO `/`, only `//`.
  * ZERO `assert` statements (uses unconditional `require(...)`), so running
    under `python3 -I -O` enforces every single soundness check.
  * ZERO lookup/precomputation tricks (no t0/t1/t2 split tables); every formula
    is written directly to mirror Sections 4-6 of `paper/paper_minmod9.tex`.

Usage:
  python3 -I -O code/audit_cert_minimal.py [--cert-dir DIR] [--workers N] [ID ...]
"""

import bisect
import glob
import os
import sys
import time

SCALE = 10 ** 12       # Scaling for V(h), L5, L7, theta, kappa, gc, total
SCALE_C3 = 10 ** 18    # Scaling for cubic tail coefficient C3
C3_RATIO = 10 ** 6     # SCALE_C3 / SCALE


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def ceil_div(num: int, den: int) -> int:
    require(den > 0, f"ceil_div bad den: {den}")
    return 0 if num <= 0 else (num + den - 1) // den


def floor_div(num: int, den: int) -> int:
    require(den > 0, f"floor_div bad den: {den}")
    return 0 if num <= 0 else num // den


def mul_up(a: int, b: int) -> int:
    return ceil_div(a * b, SCALE)


def pos_part(x: int) -> int:
    return x if x > 0 else 0


def fmt_dec(x: int, dp: int = 6, sc: int = SCALE) -> str:
    sign = "-" if x < 0 else ""
    x = -x if x < 0 else x
    whole, frac = divmod(x, sc)
    width = 12 if sc == SCALE else 18
    return f"{sign}{whole}.{str(frac).zfill(width)[:dp]}"


def sieve_primes(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    i = 2
    while i * i <= limit:
        if is_p[i]:
            step_len = (limit - i * i) // i + 1
            is_p[i * i : limit + 1 : i] = b"\x00" * step_len
        i += 1
    return [n for n in range(2, limit + 1) if is_p[n]]


def make_grid():
    """Integer grid gx = 1..512, then ceil(1.03 * cur) until > 10^7."""
    gx = list(range(1, 513))
    cur = 513
    while cur < 10_000_000:
        gx.append(cur)
        cur = (cur * 103 + 99) // 100
    gx.append(cur)
    return gx


def tail_coeff_c3(primes_10m, p_max: int, dt_num: int, dt_den: int) -> int:
    """Exact Rosser-Bernoulli tail coefficient C3 for primes p > p_max."""
    N = len(primes_10m)
    p_N = primes_10m[-1]
    require(p_N > 13 * N, f"Rosser base check failed: {p_N} <= {13 * N}")
    c_num, c_den = dt_den, dt_den - dt_num
    factor = ceil_div(c_num * 4 * dt_den * dt_den * SCALE_C3, c_den * 27 * dt_num * dt_num)
    require(
        14 * (p_N - 1) ** 2 * c_den >= c_num * (7 * p_N * p_N - 2 * p_N + 1),
        f"Tail Bernoulli growth condition failed at p_N={p_N}",
    )
    E3 = SCALE_C3
    sum_raw = 0
    for p in primes_10m:
        if p <= p_max:
            continue
        pm1 = p - 1
        sum_raw += ceil_div(factor * E3, pm1 ** 3)
        E3 += ceil_div(E3 * c_num * (7 * p * p - 2 * p + 1), c_den * (pm1 ** 3))
    return ceil_div(sum_raw, SCALE_C3) + ceil_div(factor * E3, SCALE_C3 * 1440 * N * N)


def geom_m3(q: int, gn: int, gd: int) -> int:
    """Exact upper bound on E[M_3] for prime power q-adic factor with distortion gn/gd."""
    return SCALE + ceil_div(gn * (7 * q * q - 2 * q + 1) * SCALE, gd * (q - 1) ** 3)


def geom_tail_m3(q: int, gn: int, gd: int, md: int) -> int:
    """Geometric tail for exponents > md under 2*(md+2)^3 <= q*(md+1)^3."""
    d1 = md + 1
    require(2 * (d1 + 1) ** 3 <= q * d1 ** 3, f"geom tail check failed q={q}, md={md}")
    return ceil_div(2 * gn * (q - 1) * (d1 ** 3) * SCALE, gd * (q ** (md + 1)))


def parse_cert(path: str):
    toks = iter(open(path, "r", encoding="utf-8").read().split())
    c = {}
    for k in toks:
        if k in ("id", "group"):
            c[k] = next(toks)
        elif k in ("kind", "m_min", "drop_mod", "p_max", "W_tot", "cpp_exact_scaled"):
            c[k] = int(next(toks))
        elif k in ("dt", "d5", "d7"):
            c[k] = (int(next(toks)), int(next(toks)))
        elif k == "branches":
            c["branches"] = [(int(next(toks)), int(next(toks)), int(next(toks)), int(next(toks)))
                             for _ in range(int(next(toks)))]
        elif k == "schedule":
            c["schedule"] = [(int(next(toks)), int(next(toks)), int(next(toks)))
                             for _ in range(int(next(toks)))]
        else:
            raise ValueError(f"Unknown key {k!r} in {path}")
    return c


def build_init(cert):
    """Return (L5, L7, init_probs_sorted, init_tail_m3) for all 5 certificate kinds."""
    kind, m_min, drop = cert["kind"], cert["m_min"], cert["drop_mod"]
    d5n, d5d = cert["d5"]
    d7n, d7d = cert["d7"]
    g5n, g5d = d5d, d5d - d5n
    g7n, g7d = d7d, d7d - d7n

    # Prime p = 5 distribution (common to all kinds)
    M5 = 10
    p5 = [0] * (M5 + 1)
    p5[1] = ceil_div((5 * g5d - g5n) * SCALE, 5 * g5d)
    for d in range(2, M5 + 1):
        p5[d] = ceil_div(4 * g5n * SCALE, g5d * (5 ** d))
    m3_5 = geom_m3(5, g5n, g5d)
    tm3_5 = geom_tail_m3(5, g5n, g5d, M5)

    M3 = 16
    if kind in (0, 2, 3):
        # Standard d0 = 0 mod-3 density (g3 = 6/5)
        p3 = [0] * (M3 + 1)
        p3[1] = ceil_div(9 * SCALE, 15)
        for d in range(2, M3 + 1):
            p3[d] = ceil_div(12 * SCALE, 5 * (3 ** d))
        m3_3 = geom_m3(3, 6, 5)
        tm3_3 = geom_tail_m3(3, 6, 5, M3)

        if kind == 0:
            l5_map = {(9, 15): (7, 95), (9, 0): (3, 19), (9, 111317): (3, 19),
                      (9, 111319): (3, 19), (9, 111323): (3, 19),
                      (9, 111325): (5, 33), (9, 111345): (37, 285), (7, 15): (3, 10)}
            require((m_min, drop) in l5_map, f"Unknown kind=0 spec {(m_min, drop)}")
            n, d = l5_map[(m_min, drop)]
            L5, L7 = ceil_div(n * SCALE, d), 0
        elif kind == 2:
            k2_map = {2135: ((3, 19), (293, 3800)), 2111: ((3, 19), (413, 3800)),
                      2113: ((3, 19), (413, 3800)), 2145: ((37, 285), (413, 3800)),
                      2125: ((5, 33), (2093, 19800))}
            require(drop in k2_map, f"Unknown kind=2 drop={drop}")
            (n5, d5_), (n7, d7_) = k2_map[drop]
            L5, L7 = ceil_div(n5 * SCALE, d5_), ceil_div(n7 * SCALE, d7_)
        else:
            # kind == 3: exact 2D product-measure weighted-indicator Stage-7 over den 294
            L5 = ceil_div(3 * SCALE, 19)
            drop21, drop35 = (drop not in (111335, 111363)), (drop == 111335)
            drop49 = drop in (214963, 211749, 211949)
            drop63 = drop in (214963, 211763, 111363, 211963)
            c7n, c7d = d7d, d7d - d7n
            pp294 = lambda s: pos_part(s * d7d - 294 * d7n)
            T5 = 10
            pt5 = [(5 * g5d - g5n, 5 * g5d)] + [(4 * g5n, g5d * (5 ** (t + 1))) for t in range(1, T5 + 1)]
            pt5_tn, pt5_td = g5n, g5d * (5 ** (T5 + 1))
            acc = 0
            for t5, (pn, pd_) in enumerate(pt5):
                b0 = (1 if drop49 else 7) + (0 if t5 == 0 else ((7 if drop35 else 49) + 49 * (t5 - 1)))
                c0 = (7 if drop21 else 49) + 49 * t5
                c9 = (7 if drop63 else 49) + 49 * t5
                ck = 49 * (t5 + 1)
                for inc, den_s in ((pp294(b0), 1), (pp294(b0 + c0) - pp294(b0), 5),
                                   (pp294(b0 + c0 + c9) - pp294(b0 + c0), 15)):
                    if inc > 0:
                        acc += ceil_div((1 if den_s == 1 else 2) * inc * pn * SCALE, den_s * 294 * d7d * pd_)
                for j in range(1, 15):
                    s_hi = b0 + c0 + c9 + j * ck
                    xj = pp294(s_hi) - pp294(s_hi - ck)
                    if xj > 0:
                        acc += ceil_div(2 * xj * pn * SCALE, 5 * (3 ** (j + 1)) * 294 * d7d * pd_)
                acc += ceil_div((t5 + 1) * pn * SCALE, 30 * (3 ** 15) * pd_)
            acc += ceil_div(4 * pt5_tn * SCALE, pt5_td)
            L7 = ceil_div(c7n * acc, c7d)
    else:
        # kind == 1 or kind == 4: mod-9 branch partition (27 not in D)
        require(kind in (1, 4), f"Unsupported kind={kind}")
        W, brs = cert["W_tot"], cert["branches"]
        require(sum(b[1] for b in brs) == W, f"Branch weights != W in {cert['id']}")
        max_w1 = max(sum(b[1] for b in brs if b[0] % 3 == a1) for a1 in range(3))
        max_w2 = max(b[1] for b in brs)
        max_wg = max(ceil_div(b[1] * b[2] * SCALE, W * b[3]) for b in brs)
        mwg_n, mwg_d = 0, 1
        for _r, wn, gn, gd in brs:
            if wn * gn * mwg_d > mwg_n * W * gd:
                mwg_n, mwg_d = wn * gn, W * gd
        p1s, p2s = ceil_div(max_w1 * SCALE, W), ceil_div(max_w2 * SCALE, W)
        p1lo, p2lo = floor_div(max_w1 * SCALE, W), floor_div(max_w2 * SCALE, W)
        p3 = [0] * (M3 + 1)
        p3[1] = SCALE - p1lo
        p3[2] = p1s - p2lo
        p3[3] = p2s - floor_div(mwg_n * SCALE, 3 * mwg_d)
        for k in range(4, M3 + 1):
            p3[k] = ceil_div(2 * mwg_n * SCALE, mwg_d * (3 ** (k - 2)))
        m3_3 = SCALE + 7 * p1s + 19 * p2s + ceil_div(59 * mwg_n * SCALE, 4 * mwg_d)
        tm3_3 = ceil_div(4 * mwg_n * ((M3 + 1) ** 3) * SCALE, mwg_d * (3 ** (M3 - 1)))

        # Non-nested L5 via partition-free discrete convex order (Theorem 3.2)
        c5n, c5d = d5d, d5d - d5n
        pp20 = lambda s: pos_part(s * d5d - 20 * d5n)
        L5 = 0
        for a1 in range(3):
            for a2 in range(1, 9):
                acc = 0
                for res, wn, gn, gd in brs:
                    x = pp20(1 + (5 if res % 3 == a1 else 0) + (5 if res == a2 else 0))
                    if x > 0:
                        acc += ceil_div(wn * x * SCALE, W * 20 * d5d)
                for t in range(1, 17):
                    bt = max(
                        ceil_div(wn * gn * (pp20(1 + (5 if res % 3 == a1 else 0) + (5 if res == a2 else 0) + 5 * t)
                                            - pp20(1 + (5 if res % 3 == a1 else 0) + (5 if res == a2 else 0) + 5 * (t - 1))) * SCALE,
                                 W * gd * 20 * d5d)
                        for res, wn, gn, gd in brs
                    )
                    if bt > 0:
                        acc += ceil_div(bt, 3 ** t)
                acc += ceil_div(max_wg, 8 * (3 ** 16))
                L5 = max(L5, ceil_div(c5n * acc, c5d))

        if kind == 1:
            c7n, c7d = d7d, d7d - d7n
            pp42 = lambda s: pos_part(s * d7d - 42 * d7n)
            T5, T3 = 14, 16
            pt5 = [(5 * g5d - g5n, 5 * g5d)] + [(4 * g5n, g5d * (5 ** (t + 1))) for t in range(1, T5 + 1)]
            pt5_tn, pt5_td = g5n, g5d * (5 ** (T5 + 1))
            L7 = 0
            for a1 in range(3):
                for a2 in range(1, 9):
                    m1_v = sum(ceil_div(wn * (1 + (1 if res % 3 == a1 else 0) + (1 if res == a2 else 0)) * SCALE, W)
                               for res, wn, _, _ in brs) + ceil_div(max_wg, 2)
                    acc = 0
                    for t5, (pn, pd_) in enumerate(pt5):
                        mult = 7 * (t5 + 1)
                        for res, wn, _, _ in brs:
                            s42 = 1 + 7 * t5 + ((1 + 7 * t5) if res % 3 == a1 else 0) + (mult if res == a2 else 0)
                            x = pp42(s42)
                            if x > 0:
                                acc += ceil_div(wn * pn * x * SCALE, W * pd_ * 42 * d7d)
                        for t in range(1, T3 + 1):
                            bt = 0
                            for res, wn, gn, gd in brs:
                                s42 = 1 + 7 * t5 + ((1 + 7 * t5) if res % 3 == a1 else 0) + (mult if res == a2 else 0)
                                diff = pp42(s42 + mult * t) - pp42(s42 + mult * (t - 1))
                                if diff > 0:
                                    bt = max(bt, ceil_div(wn * gn * diff * SCALE, W * gd * 42 * d7d))
                            if bt > 0:
                                acc += ceil_div(bt * pn, (3 ** t) * pd_)
                        acc += ceil_div(max_wg * (t5 + 1) * pn, 12 * (3 ** T3) * pd_)
                    acc += ceil_div(3 * m1_v * pt5_tn, pt5_td)
                    L7 = max(L7, ceil_div(c7n * acc, c7d))
        else:
            L7 = 0

    mp_init = {}
    for d3 in range(1, M3 + 1):
        for d5 in range(1, M5 + 1):
            mp_init[d3 * d5] = mp_init.get(d3 * d5, 0) + mul_up(p3[d3], p5[d5])
    return L5, L7, sorted(mp_init.items()), mul_up(tm3_3, m3_5) + mul_up(m3_3, tm3_5)


def is_excluded_prime(kind: int, drop: int, p: int) -> bool:
    return (
        (kind == 0 and drop == 111317 and p in (11, 13, 17))
        or (kind == 0 and drop == 111319 and p in (11, 13, 19))
        or (kind == 0 and drop == 111323 and p in (11, 13, 23))
        or (kind == 0 and drop in (111325, 111345) and p in (11, 13))
        or (kind == 2 and drop == 2111 and p == 11)
        or (kind == 2 and drop == 2113 and p == 13)
        or (kind == 3 and drop == 211719 and p in (17, 19))
        or (kind == 3 and drop in (211763, 211749) and p == 17)
        or (kind == 3 and drop in (211949, 211963) and p == 19)
        or (kind == 3 and drop == 211723 and p in (17, 23))
        or (kind == 3 and drop == 211923 and p in (19, 23))
        or (kind == 3 and drop in (111335, 111363) and p in (11, 13))
        or (kind == 4 and drop == 111327 and p in (11, 13))
        or (kind == 4 and drop == 2711 and p == 11)
    )


def audit_one(args):
    path, primes_10m, gx, C3_init = args
    cert = parse_cert(path)
    cid, grp, kind, drop, p_max, sched = (
        cert["id"], cert["group"], cert["kind"], cert["drop_mod"], cert["p_max"], cert["schedule"]
    )
    expected = [p for p in primes_10m if 7 <= p <= p_max]
    require(len(sched) == len(expected), f"Schedule length mismatch in {cid}")
    for (p, kn, kd), ep in zip(sched, expected):
        require(p == ep and 0 < kn < kd, f"Invalid (p, kn, kd)={(p, kn, kd)} in {cid}")

    B, xmax = len(gx), gx[-1]
    L5, L7, init_p, init_tail_m3 = build_init(cert)
    C3 = C3_init
    V = [ceil_div(C3 * (h ** 3), C3_RATIO) for h in gx]

    def eval_V_up(h: int) -> int:
        if h >= xmax:
            return ceil_div(C3 * (h ** 3), C3_RATIO)
        idx = bisect.bisect_left(gx, h)
        if gx[idx] == h:
            return V[idx]
        x0, x1 = gx[idx - 1], gx[idx]
        return V[idx - 1] + ceil_div((V[idx] - V[idx - 1]) * (h - x0), x1 - x0)

    # Static grid-index lookup so we do not repeat bisect_left at every prime
    # (exact hit: (e+1, 0, idx, 0, 0); interp: (e+1, 1, idx-1, he-x0, x1-x0); tail: (e+1, 2, he^3, 0, 0)).
    h3 = [h ** 3 for h in gx]
    he_lookup = []
    for h in gx:
        row = []
        for e in range(1, 11):
            he = h * (e + 1)
            if he >= xmax:
                row.append((e + 1, 2, he ** 3, 0, 0))
            else:
                idx = bisect.bisect_left(gx, he)
                if gx[idx] == he:
                    row.append((e + 1, 0, idx, 0, 0))
                else:
                    row.append((e + 1, 1, idx - 1, he - gx[idx - 1], gx[idx] - gx[idx - 1]))
        he_lookup.append(row)

    k42_41 = ceil_div(42 * SCALE, 41)
    k294_293 = ceil_div(294 * SCALE, 293)
    mult_L7 = SCALE
    for p, kn, kd in reversed(sched):
        qm1, cn, cd = p - 1, kd, kd - kn
        gcn, gcd = (p, 1) if p * cd < cn else (cn, cd)
        gc_up, theta_cap = ceil_div(gcn * SCALE, gcd), floor_div(gcd * SCALE, gcn)
        mult_lp = (SCALE - V[0]) if V[0] < SCALE else 0
        if p == 7:
            mult_L7 = mult_lp
        p_is_drop = is_excluded_prime(kind, drop, p)
        p_is_7_ext = (p == 7 and kind in (1, 2, 3))
        p_is_7_k0 = (p == 7 and kind in (0, 4))
        kap7_1 = k294_293 if (kind == 3 and drop in (214963, 211749, 211949)) else k42_41
        ppows = [p ** k for k in range(12)]

        # Cubic tail step bound
        C3_n = (C3 + ceil_div(C3 * gcn * (7 * p * p - 2 * p + 1), gcd * (qm1 ** 3))
                + ceil_div(cn * mult_lp * C3_RATIO, cd * qm1 * xmax * xmax))

        # Direct evaluation of T_p V(h) at every grid node
        Vn = [0] * B
        for b, h in enumerate(gx):
            lp_up, kap_up = 0, gc_up
            if p_is_7_ext:
                if h == 1 and kap7_1 < kap_up:
                    kap_up = kap7_1
            elif p_is_7_k0 or p_is_drop:
                an = pos_part(p * h - qm1)
                ad = p * qm1
                diff_a = an * kd - kn * ad
                if diff_a > 0:
                    lp_up = ceil_div(cn * diff_a * SCALE, cd * ad * kd)
                elif diff_a < 0 and an < ad:
                    kap_up = min(kap_up, ceil_div(ad * SCALE, ad - an))
            else:
                diff_a = h * kd - kn * qm1
                if diff_a > 0:
                    lp_up = ceil_div(cn * diff_a * SCALE, cd * qm1 * kd)
                elif diff_a < 0 and h < qm1:
                    kap_up = min(kap_up, ceil_div(qm1 * SCALE, qm1 - h))

            vh = V[b]
            dv = 0
            for e1, mode, i0, num_dx, den_dx in he_lookup[b]:
                if mode == 0:
                    vhe = V[i0]
                elif mode == 1:
                    vhe = V[i0] + ceil_div((V[i0 + 1] - V[i0]) * num_dx, den_dx)
                else:
                    vhe = ceil_div(C3 * i0, C3_RATIO)
                d_diff = vhe - vh
                if d_diff > 0:
                    dv += ceil_div(qm1 * d_diff, ppows[e1])
            dv += ceil_div(ceil_div(C3 * h3[b] * 2197, C3_RATIO), ppows[11])
            th = dv if dv < theta_cap else theta_cap
            Vn[b] = mul_up(lp_up, mult_lp) + vh + ceil_div(th * kap_up + (dv - th) * gc_up, SCALE)

        # Exact integer convex upper closure + explicit monotonicity & convexity checks
        V_new = [0] * B
        V_new[0] = Vn[0]
        V_new[1] = max(Vn[1], V_new[0])
        for b in range(2, B):
            dx_prev, dx_cur = gx[b - 1] - gx[b - 2], gx[b] - gx[b - 1]
            min_v = V_new[b - 1] + ceil_div((V_new[b - 1] - V_new[b - 2]) * dx_cur, dx_prev)
            V_new[b] = max(Vn[b], min_v)
            require(V_new[b] >= V_new[b - 1], f"Monotonicity fail in {cid} p={p} b={b}")
            require((V_new[b] - V_new[b - 1]) * dx_prev >= (V_new[b - 1] - V_new[b - 2]) * dx_cur,
                    f"Convexity fail in {cid} p={p} b={b}")
        V = V_new

        # Boundary glue to cubic tail at xmax
        C3 = max(
            C3_n,
            ceil_div(V[-1] * C3_RATIO, xmax ** 3),
            ceil_div((V[-1] - V[-2]) * C3_RATIO, 3 * xmax * xmax * (gx[-1] - gx[-2])),
        )

    C3_glob = max([C3] + [ceil_div(V[b] * C3_RATIO, gx[b] ** 3) for b in range(B)])
    init_exp = sum(mul_up(pr, eval_V_up(h)) for h, pr in init_p) + ceil_div(init_tail_m3 * C3_glob, SCALE_C3)
    mult_L5 = (SCALE - V[0]) if V[0] < SCALE else 0
    tot = mul_up(L5, mult_L5) + mul_up(L7, mult_L7) + init_exp
    cpp_tot = cert["cpp_exact_scaled"]
    require(tot == cpp_tot, f"MISMATCH in {cid}: AUDIT={tot} != CPP={cpp_tot}")
    if grp in ("T1", "T2"):
        require(tot < SCALE, f"Expected < 1 for {cid}, got {tot}")
        status = "PASS (<1)"
    elif grp == "NC":
        require(tot > SCALE, f"Expected > 1 for {cid}, got {tot}")
        status = "OK (>1)"
    else:
        status = "RECORD"
    return cid, L5, L7, init_exp, tot, cpp_tot, status


def main():
    t0 = time.monotonic()
    cdir, workers, wanted = "", 1, []
    argv, i = sys.argv[1:], 0
    while i < len(argv):
        a = argv[i]
        if a == "--cert-dir" and i + 1 < len(argv):
            cdir, i = argv[i + 1], i + 2
        elif a.startswith("--cert-dir="):
            cdir, i = a.split("=", 1)[1], i + 1
        elif a in ("-j", "--workers") and i + 1 < len(argv):
            workers, i = max(1, int(argv[i + 1])), i + 2
        elif a.startswith("--workers="):
            workers, i = max(1, int(a.split("=", 1)[1])), i + 1
        else:
            wanted.append(a)
            i += 1
    if not cdir:
        cdir = os.environ.get("CERT_DIR") or ("certs_r2" if os.path.isdir("certs_r2") else "../certs_r2")

    paths = sorted(glob.glob(os.path.join(cdir, "*.cert")))
    if wanted:
        ws = set(wanted)
        paths = [p for p in paths if os.path.splitext(os.path.basename(p))[0] in ws]
    require(bool(paths), f"No matching .cert files in {cdir}")

    primes_10m = sieve_primes(10_000_000)
    gx = make_grid()
    tc_cache = {}
    tasks = []
    for p in paths:
        c = parse_cert(p)
        key = (c["p_max"], c["dt"][0], c["dt"][1])
        if key not in tc_cache:
            tc_cache[key] = tail_coeff_c3(primes_10m, *key)
        tasks.append((p, primes_10m, gx, tc_cache[key]))

    if workers == 1 or len(tasks) == 1:
        results = [audit_one(t) for t in tasks]
    else:
        import multiprocessing as mp
        with mp.get_context("fork").Pool(processes=workers) as pool:
            results = pool.map(audit_one, tasks)

    for cid, L5, L7, e0, tot, cpp_tot, st in results:
        print(f"  [{cid:14s}] L5={fmt_dec(L5,4)} L7={fmt_dec(L7,4)} E0={fmt_dec(e0,4)} "
              f"| AUDIT={fmt_dec(tot,6)} CPP={fmt_dec(cpp_tot,6)} (EXACT, diff=0)  {st}", flush=True)
    print(f"\nMINIMAL AUDIT PASSED ({len(results)} certs, elapsed {time.monotonic()-t0:.2f}s)")


if __name__ == "__main__":
    main()
