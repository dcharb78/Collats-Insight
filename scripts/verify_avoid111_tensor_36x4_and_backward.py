"""Self-Contained Pure-Integer Verification Script #1:
  1. 111-Free (Avoiding 7 mod 8) Exact mod-64 Funnel onto 59 mod 64 (= -5 mod 64),
     mod 2^m Min-Mean-Cycle S/k = 3/2, and L = 48 Survival Suppression (601.6M x).
  2. Zero-Start-Enumeration Boolean Carry-Bond Tensor Contraction for Fixed-Period
     Cycles on 3x+1 (0 nontrivial) vs 3x-1 (catches n=5, 17) vs 5x+1 (catches n=13, 17),
     PLUS Exact 36x4 Left-Aligned Single-Rung Scale & 72-Bit Orbit Uniqueness Check.
  3. Backward Spine-Core v_2 in {1, 2} (in_deg <= 1) vs v_2 >= 3 Loop-Edge Witnesses
     & Exact Continued-Fraction Semiconvergent Verification (30,982,028,063,327,634).

AST-pure integer arithmetic: FLOATS=0, TRUE_DIVS=0, RAND=0. Zero external dependencies.
"""
import hashlib
import json
import pathlib
import sys


def v2_int(x):
    return (x & -x).bit_length() - 1


def scaled_ppm(num, den):
    if den == 0:
        return 0
    if num >= 0:
        return (num * 1000000) // den
    return -(((-num) * 1000000) // den)


def syr_step(x, mult=3, b_add=1):
    raw = mult * x + b_add
    v = v2_int(raw)
    return raw >> v, v


def is_spine_Sm(t):
    if t < 1:
        return 0
    val = 3 * t + 1
    if (val & (val - 1)) != 0:
        return 0
    e = val.bit_length() - 1
    if (e & 1) != 0 or e < 2:
        return 0
    return e >> 1


def highest_00_pos(x):
    L = x.bit_length()
    for q in range(L - 2, -1, -1):
        if ((x >> q) & 3) == 0:
            return q
    return -1


def zone_abc(x, mult=3, b_add=1):
    L = x.bit_length()
    raw = mult * x + b_add
    if raw < (1 << (L + 1)):
        return "A"
    if raw < (5 << (L - 1)):
        return "B"
    return "C"


def run_module1():
    violations = 0
    checked_odd = 0
    v1_count = 0
    mod16_11_funnel = {
        "11mod64_v3ge3_drop": 0,
        "43mod64_v3eq2_drop": 0,
        "27mod64_hits_111": 0,
        "59mod64_survives": 0,
    }

    for x in range(1, 16384, 2):
        if (x & 7) == 7:
            continue
        checked_odd += 1
        y1, v1 = syr_step(x, 3, 1)
        if v1 == 1:
            v1_count += 1
            if (y1 & 3) != 1:
                violations += 1
            y2, v2 = syr_step(y1, 3, 1)
            r16 = x & 15
            if r16 == 3:
                if v2 < 3 or y2 >= x:
                    violations += 1
            elif r16 == 11:
                if v2 != 2:
                    violations += 1
                y3, v3 = syr_step(y2, 3, 1)
                r64 = x & 63
                if r64 == 11:
                    if (y2 & 7) != 5 or v3 < 3 or y3 >= x:
                        violations += 1
                    mod16_11_funnel["11mod64_v3ge3_drop"] += 1
                elif r64 == 43:
                    if (y2 & 7) != 1 or v3 != 2 or y3 >= x:
                        violations += 1
                    mod16_11_funnel["43mod64_v3eq2_drop"] += 1
                elif r64 == 27:
                    if (y2 & 7) != 7:
                        violations += 1
                    mod16_11_funnel["27mod64_hits_111"] += 1
                elif r64 == 59:
                    if (y2 & 7) != 3 or v3 != 1 or y3 <= x:
                        violations += 1
                    mod16_11_funnel["59mod64_survives"] += 1
                else:
                    violations += 1
            else:
                violations += 1

    # Exact mod 2^m Bellman-Ford proving min(halvings / odd) = 3/2 avoiding 7 mod 8
    automaton_checks = []
    for m in range(3, 9):
        M = 1 << m
        allowed = [r for r in range(M) if (r & 7) != 7]
        idx = {r: i for i, r in enumerate(allowed)}
        nV = len(allowed)
        edges = []
        for r in allowed:
            u = idx[r]
            for b in (0, 1):
                val = r + (b << m)
                if (r & 1) == 0:
                    nxt = (val >> 1) & (M - 1)
                    o, h = 0, 1
                else:
                    nxt = ((3 * val + 1) >> 1) & (M - 1)
                    o, h = 1, 1
                if (nxt & 7) != 7:
                    edges.append((u, idx[nxt], o, h))

        dist = [0] * nV
        for _ in range(nV):
            changed = False
            for u, v, o, h in edges:
                w = 3 * o - 2 * h
                if dist[u] + w > dist[v]:
                    dist[v] = dist[u] + w
                    changed = True
            if not changed:
                break
        pos_cyc = False
        for u, v, o, h in edges:
            if dist[u] + (3 * o - 2 * h) > dist[v]:
                pos_cyc = True
                violations += 1
                break

        w0 = (M - 5) & (M - 1)
        w1 = (M - 7) & (M - 1)
        w2 = (M - 10) & (M - 1)
        edge_set = set(edges)
        has_m5_m7 = (
            (idx[w0], idx[w1], 1, 1) in edge_set
            and (idx[w1], idx[w2], 1, 1) in edge_set
            and (idx[w2], idx[w0], 0, 1) in edge_set
        )
        if not has_m5_m7:
            violations += 1
        automaton_checks.append({
            "m": m,
            "mod": M,
            "pos_cyc_gt_2_over_3": pos_cyc,
            "minus5_minus7_cycle_present": has_m5_m7,
        })

    # Verify x = 7 mod 8 <=> shortcut parity prefix [1, 1, 1]
    for r in range(1, 64, 2):
        c = r
        p3 = []
        for _ in range(3):
            if (c & 1) == 1:
                p3.append(1)
                c = (3 * c + 1) >> 1
            else:
                p3.append(0)
                c >>= 1
        if (p3 == [1, 1, 1]) != ((r & 7) == 7):
            violations += 1

    # Exact survival word DP: unrestricted vs 111-free up to L = 48
    pow3 = [1] * 65
    pow2 = [1] * 65
    for i in range(1, 65):
        pow3[i] = pow3[i - 1] * 3
        pow2[i] = pow2[i - 1] * 2

    dp_unrest = {0: 1}
    dp_no111 = {(0, 0): 1}
    survival_table = []
    for L in range(1, 49):
        nxt_u = {}
        for a, cnt in dp_unrest.items():
            if pow3[a] >= pow2[L]:
                nxt_u[a] = nxt_u.get(a, 0) + cnt
            if pow3[a + 1] >= pow2[L]:
                nxt_u[a + 1] = nxt_u.get(a + 1, 0) + cnt
        dp_unrest = nxt_u

        nxt_n = {}
        for (a, run), cnt in dp_no111.items():
            if pow3[a] >= pow2[L]:
                nxt_n[(a, 0)] = nxt_n.get((a, 0), 0) + cnt
            if run < 2 and pow3[a + 1] >= pow2[L]:
                nxt_n[(a + 1, run + 1)] = nxt_n.get((a + 1, run + 1), 0) + cnt
        dp_no111 = nxt_n

        tot_u = sum(dp_unrest.values())
        tot_n = sum(dp_no111.values())
        if L in (16, 32, 48):
            survival_table.append({
                "L": L,
                "unrestricted_surv": tot_u,
                "no111_surv": tot_n,
                "suppression_factor_int": tot_u // tot_n if tot_n > 0 else -1,
            })

    return {
        "violations": violations,
        "checked_odd_no111": checked_odd,
        "v1_count": v1_count,
        "mod16_11_funnel": mod16_11_funnel,
        "automaton_checks": automaton_checks,
        "survival_compression": survival_table,
    }


def tensor_cycle_search_word(vs, mult=3, b_add=1, max_bits=12):
    """Zero-branching bit-slice Boolean carry-bond contraction for a fixed
    odd-step valuation tuple vs = (v_0, ..., v_{W-1}).
    At each bit slice j >= 1, oddness of mult uniquely determines x_t[j] = (target ^ c_t) & 1.
    A genuine positive integer cycle of bit-width <= max_bits exists iff the closed-top
    boundary condition holds (all carries c_t == 0 and all upper bits == 0).
    """
    W = len(vs)
    total_slices = max_bits + max(vs) + 1
    bits = [[0] * (total_slices + 1) for _ in range(W)]
    c = [0] * W
    for t in range(W):
        bits[t][0] = 1
        raw = mult * 1 + b_add
        if (raw & 1) != 0:
            return {"closed_top": False, "xs": []}
        c[t] = raw >> 1

    for j in range(1, total_slices):
        for t in range(W):
            vt = vs[t]
            target = 0 if j < vt else bits[(t + 1) % W][j - vt]
            b = (target ^ c[t]) & 1
            bits[t][j] = b
            c[t] = (mult * b + c[t]) >> 1

    closed_top = all(c[t] == 0 for t in range(W))
    if closed_top:
        for t in range(W):
            for j in range(max_bits, total_slices):
                if bits[t][j] != 0:
                    closed_top = False
                    break
            if not closed_top:
                break

    if not closed_top:
        return {"closed_top": False, "xs": []}

    xs = []
    for t in range(W):
        val = 0
        for j in range(max_bits):
            if bits[t][j]:
                val |= (1 << j)
        xs.append(val)

    ok = all(x > 0 for x in xs) and all(
        mult * xs[t] + b_add == (xs[(t + 1) % W] << vs[t]) for t in range(W)
    )
    return {"closed_top": ok, "xs": xs if ok else []}


def scan_tensor_cycles(W, max_v, mult=3, b_add=1, B_bits=12):
    found = []
    tested = 0
    zoneA_viol = 0

    def gen(pos, cur, s_sum):
        nonlocal tested, zoneA_viol
        if pos == W:
            tcur = tuple(cur)
            for rot in range(1, W):
                if tcur[rot:] + tcur[:rot] < tcur:
                    return
            p2 = 1 << s_sum
            pm = mult ** W
            if b_add > 0 and p2 <= pm:
                return
            if b_add < 0 and p2 >= pm:
                return
            tested += 1
            res = tensor_cycle_search_word(tcur, mult=mult, b_add=b_add, max_bits=B_bits)
            if res["closed_top"]:
                xs = res["xs"]
                if mult == 3 and b_add == 1:
                    for x in xs:
                        if zone_abc(x, 3, 1) == "A":
                            q = highest_00_pos(x)
                            if q < 0 or is_spine_Sm(x >> (q + 2)) == 0:
                                zoneA_viol += 1
                found.append({"vs": list(tcur), "S": s_sum, "min_x": min(xs), "xs": xs})
            return
        for v in range(1, max_v + 1):
            cur.append(v)
            gen(pos + 1, cur, s_sum + v)
            cur.pop()

    gen(0, [], 0)
    return {"tested": tested, "found": found, "zoneA_viol": zoneA_viol}


def run_module2():
    violations = 0
    t3p_words = 0
    t3p_nontriv = 0
    t3p_zoneA_viol = 0
    mins_3m1 = set()
    mins_5p1 = set()

    for W in range(1, 8):
        r3p = scan_tensor_cycles(W, max_v=4, mult=3, b_add=1, B_bits=12)
        t3p_words += r3p["tested"]
        t3p_zoneA_viol += r3p["zoneA_viol"]
        for c in r3p["found"]:
            if c["min_x"] != 1:
                t3p_nontriv += 1
                violations += 1
        r3m = scan_tensor_cycles(W, max_v=4, mult=3, b_add=-1, B_bits=12)
        for c in r3m["found"]:
            mins_3m1.add(c["min_x"])

    for W in range(1, 6):
        r5p = scan_tensor_cycles(W, max_v=5, mult=5, b_add=1, B_bits=12)
        for c in r5p["found"]:
            mins_5p1.add(c["min_x"])

    if 5 not in mins_3m1 or 17 not in mins_3m1 or 13 not in mins_5p1 or 17 not in mins_5p1:
        violations += 1
    if t3p_zoneA_viol != 0:
        violations += 1

    # Left-aligned 36x4 Single-Rung scale + 72-bit live orbit uniqueness check
    q33 = 130441933147714940
    pow3_35 = 3 ** 35
    pow3_36 = 3 ** 36
    if not (pow3_35 < q33 < pow3_36 and (1 << 57) < pow3_36 < (1 << 58)):
        violations += 1

    seed72 = (1 << 71) + 9780657631
    cur = seed72
    orbit_vals = [cur]
    S_acc = 0
    for step in range(1, 201):
        cur, v = syr_step(cur, 3, 1)
        S_acc += v
        if cur.bit_length() < 60:
            break
        orbit_vals.append(cur)
        if step == 36:
            m36 = min(orbit_vals[:36])
            lhs = (cur << S_acc) - (pow3_36 * seed72)
            if lhs <= 0 or (3 * m36 * lhs >= 37 * pow3_36 * seed72):
                violations += 1

    def col_bit(val, col1):
        L = val.bit_length()
        return 0 if col1 > L else ((val >> (L - col1)) & 1)

    total_windows = len(orbit_vals) - 36
    pats_36x4 = set()
    pats_36x1 = set()
    for i in range(total_windows):
        pats_36x4.add(tuple(
            (col_bit(orbit_vals[i + j], 2),
             col_bit(orbit_vals[i + j], 57),
             col_bit(orbit_vals[i + j], 58),
             col_bit(orbit_vals[i + j], 59))
            for j in range(36)
        ))
        pats_36x1.add(tuple(col_bit(orbit_vals[i + j], 2) for j in range(36)))
    if len(pats_36x4) != total_windows:
        violations += 1

    return {
        "violations": violations,
        "tensor_3x_plus_1_words": t3p_words,
        "tensor_3x_plus_1_nontrivial": t3p_nontriv,
        "tensor_3x_minus_1_mins": sorted(mins_3m1),
        "tensor_5x_plus_1_mins": sorted(mins_5p1),
        "windows_tested_ge60bits": total_windows,
        "unique_36x4": len(pats_36x4),
        "unique_36x1_col2_only": len(pats_36x1),
    }


def run_module3():
    violations = 0
    in0 = 0
    in1 = 0
    for y in range(1, 16384, 2):
        preds = []
        for a in (1, 2):
            num = (y << a) - 1
            if num % 3 == 0:
                x = num // 3
                if x > 0 and (x & 1) == 1:
                    yc, vc = syr_step(x, 3, 1)
                    if yc == y and vc == a:
                        preds.append((x, a))
        if y % 3 == 0:
            if len(preds) != 0:
                violations += 1
            in0 += 1
        else:
            if len(preds) != 1:
                violations += 1
            in1 += 1

    # Explicit v_2 >= 3 cycle-edge witnesses (3x-1 n=17 and 5x+1 n=13)
    c3m1 = []
    cur = 17
    for _ in range(7):
        nxt, v = syr_step(cur, 3, -1)
        c3m1.append((cur, nxt, v))
        cur = nxt
    c5p1 = []
    cur = 13
    for _ in range(3):
        nxt, v = syr_step(cur, 5, 1)
        c5p1.append((cur, nxt, v))
        cur = nxt
    if not any(e[2] >= 3 for e in c3m1) or not any(e[2] >= 3 for e in c5p1):
        violations += 1

    # Exact CF semiconvergent identity for 30,982,028,063,327,634
    q31, p31 = 5750934602875680, 9115015689657667
    q32, p32 = 6234549927241963, 9881527843552324
    q33, p33 = 130441933147714940, 206745572560704147
    if (p31 * q32 - q31 * p32 != 1) or (p33 * q32 - q33 * p32 != 1):
        violations += 1
    if (p31 + q31) + (p32 + q32) != 30982028063327634:
        violations += 1

    return {
        "violations": violations,
        "spine_core_in0": in0,
        "spine_core_in1": in1,
        "3m1_n17_v2ge3_edges": [e for e in c3m1 if e[2] >= 3],
        "5p1_n13_v2ge3_edges": [e for e in c5p1 if e[2] >= 3],
        "semiconvergent_31_plus_32": (p31 + q31) + (p32 + q32),
        "convergent_33_total": p33 + q33,
    }


def main():
    m1 = run_module1()
    m2 = run_module2()
    m3 = run_module3()
    tot_v = m1["violations"] + m2["violations"] + m3["violations"]
    out = {
        "total_violations": tot_v,
        "module1_avoid111": m1,
        "module2_tensor_and_36x4": m2,
        "module3_backward_in1_and_cf": m3,
    }
    encoded = json.dumps(out, sort_keys=True, indent=2).encode("utf-8")
    sha16 = hashlib.sha256(encoded).hexdigest()[:16]
    out["sha16"] = sha16

    res_dir = pathlib.Path(__file__).resolve().parent.parent.joinpath("results")
    res_dir.mkdir(parents=True, exist_ok=True)
    res_dir.joinpath("avoid111_tensor_36x4_backward.json").write_text(
        json.dumps(out, sort_keys=True, indent=2) + "\n", encoding="utf-8"
    )
    print(f"SCRIPT1_SHA16={sha16} TOTAL_VIOLATIONS={tot_v}")
    print(f"  111-free L=48 suppression: {m1['survival_compression'][-1]['suppression_factor_int']}x")
    print(f"  Tensor W=1..7: 3x+1 nontriv={m2['tensor_3x_plus_1_nontrivial']} | 3x-1={m2['tensor_3x_minus_1_mins']} | 5x+1={m2['tensor_5x_plus_1_mins']}")
    print(f"  Live 72-bit 36x4 unique: {m2['unique_36x4']}/{m2['windows_tested_ge60bits']} vs col2-only {m2['unique_36x1_col2_only']}/{m2['windows_tested_ge60bits']}")
    if tot_v != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
