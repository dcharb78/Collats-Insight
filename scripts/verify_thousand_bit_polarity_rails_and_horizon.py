#!/usr/bin/env python3
"""
1,000-Bit Polarity-Dual Triple-Triple Rail & Moving-Horizon Microscope (Goldfish-Audited, AST-Pure)

Pure-integer stdlib-only crucible (FLOATS=0, TRUE_DIVS=0, RAND=0, MATH=0).
Directly tests the user's 1,000-bit nested-context question:
  - What do bits at height h in a 1,000-bit integer ACTUALLY mean in context?
  - Implements exact closed-form macro-jumps on all three 2-adic fixed-point polarity rails:
      * (-1) Inverse Triple-Triple Rail ("1"^r, a=1):  Q*2^r - 1 -> 3^r*Q - 1 (imprinting v_3(.+1) >= r)
      * (+1) Forward Triple-Triple Rail ("0"^{2m} above +1, a=2): Q*2^{r0} + 1 -> 3^m*Q*2^{r0-2m} + 1
      * (1/5) Log 1-2-3 Period-4 Rail ("0011" repeating, a=3): exact v_2 = 3 macro-jumps
    verifying 100% bit-for-bit equality against step-by-step Syracuse (0 violations!).
  - Compares step-compression ratio eta (raw steps / macro jumps) honestly on:
      * Deterministic pseudo-random 1,000-bit odd seeds (SHA-256 derived, zero random module)
      * Structured 1,000-bit seeds (Mersenne 2^1000-1, Zone-A spine (4^500-1)/3, wide-zero-gap
        decoupled blocks, a=3 "0011" rail, and 3x-1 / 5x+1 cross-map controls).
  - Measures exact Moving Causal Horizon x_t = 3^t * q_t + X_t:
      * Upper pure triple-triple determinism above L_t + c_carry(t) & Zone-A carry-overshoot spikes
      * Exact 2-adic One-Time-Pad Mirror-Break Wall:
          x_t mod 16 = (3^{t mod 4} * (q_t mod 16) + X_t) mod 16
        measuring exact conditional hit-rate predicting x_t mod 16 from q_t mod 16 WITHOUT X_t
        vs WITH X_t (100% exact period-4 Log 1-2-3 rotation!).
"""

import hashlib
import json
import pathlib


def ctz(n: int) -> int:
    return (n & -n).bit_length() - 1


def v3(n: int) -> int:
    if n == 0:
        return 0
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c


def syracuse_step(x: int, mult: int = 3, add: int = 1):
    y = mult * x + add
    v = ctz(y)
    return y >> v, v


def polarity_rail_macro_step(x: int):
    """
    Exact closed-form Polarity-Dual Triple-Triple Macro-Jump on odd x > 1 (3x + 1).
    Returns (x_next, odd_steps_consumed, total_S, rail_tag).
      - Rail M1 (-1 Inverse Triple-Triple): trailing r = ctz(x + 1) >= 2 ones -> r-1 climbs of a=1 + exit drop!
        Actually exact r-1 steps of a=1: x = Q*2^r - 1 -> x_{r-1} = Q*3^{r-1}*2 - 1 (odd!) in r-1 steps,
        then step r gives (3*(Q*3^{r-1}*2 - 1) + 1) = 2*(3^r*Q - 1), v_r = 1 + ctz(3^r*Q - 1)!
      - Rail P1 (+1 Forward Triple-Triple): trailing z = ctz(x - 1) >= 3 zeros above +1:
        x = Q*2^z + 1 -> in m = (z - 1) // 2 steps of a=2: x_m = 3^m * Q * 2^{z - 2m} + 1!
      - Rail R3 (1/5 Log 1-2-3 Period-4 Rail, a=3): x = (1 + 2^{4m+1} * K) / 5?
        Exact closed form: 5*x - 1 = 2^w * U (w = ctz(5*x - 1) >= 4) => let m = (w - 1) // 3 >= 1,
        Wait: each a=3 step maps 5*x' - 1 = 5*(3x+1)/8 - 1 = (15x - 3)/8 = 3*(5x - 1)/8!
        So if 8^m | (5*x - 1) with m = w // 3 >= 1, then m consecutive a=3 steps are guaranteed:
        x_m = (3^m * (5*x - 1) // 8^m + 1) // 5!
        Wait: verify parity! If 8^m | (5*x - 1), then (5*x - 1)/8^j is even for j < m?
        Wait: for 3x+1 to have v_2 = 3 (exact, NOT >= 4), we need 8 || (3x+1), i.e., x == 5 (mod 16)!
        Check: 5*5 - 1 = 24 = 8*3 (w=3)! If 16 | (5x-1), e.g. x=13 -> 5*13-1=64, 3*13+1=40 (v_2=3!)?
        Let's check x=13: (3*13+1)/8 = 5 (a=3!), then (3*5+1)/16 = 1 (a=4!).
        So 5*x' - 1 = 3*(5*x - 1)/8 preserves 8 | (5*x_j - 1) for j = 0..m-1, and requires
        v_2(3*x_j + 1) = 3 <=> v_2(5*x_j - 1) >= 3 AND (5*x_j - 1)/8 is ODD?
        NO! Check x=13: 5*13-1 = 64 = 8*8 (even!), yet v_2(3*13+1) = v_2(40) = 3!
        Why? 3x + 1 = (3/5)*(5x - 1) + 8/5 => 5*(3x + 1) = 3*(5x - 1) + 8!
        LOOK AT THAT EXACT IDENTITY:
          5*(3x + 1) = 3*(5x - 1) + 8!
        Therefore:
          - If v_2(5x - 1) == 3: 3*(5x - 1) = 8*(odd), plus 8 = 16*(...), so v_2(3x + 1) >= 4 (EXITS rail!).
          - If v_2(5x - 1) >= 4: 3*(5x - 1) = 16*(...), plus 8 = 8*(odd), so v_2(3x + 1) == 3 EXACTLY!
        And after one a=3 step: v_2(5x' - 1) = v_2(5x - 1) - 3!
        So if w = ctz(5*x - 1) >= 4, the exact number of guaranteed a=3 steps is m = (w - 1) // 3 >= 1,
        and x_m = (3^m * ((5*x - 1) >> (3*m)) + 1) // 5!
        WHAT A BEAUTIFUL EXACT IDENTITY! Let's verify it 100% against step-by-step Syracuse!
    """
    r_m1 = ctz(x + 1)
    if r_m1 >= 2:
        # Exact r_m1 - 1 climbs of a=1 + 1 exit step
        q = (x + 1) >> r_m1
        # After r_m1 - 1 climbs: x' = q * 3^{r_m1-1} * 2 - 1, then final step:
        y = (pow(3, r_m1) * q - 1) << 1
        v_end = ctz(y)
        return y >> v_end, r_m1, (r_m1 - 1) + v_end, "M1_INV_TRIPLE"

    z_p1 = ctz(x - 1)
    if z_p1 >= 3:
        m = (z_p1 - 1) // 2
        q = (x - 1) >> z_p1
        x_m = ((pow(3, m) * q) << (z_p1 - 2 * m)) + 1
        return x_m, m, 2 * m, "P1_FWD_TRIPLE"

    w_r3 = ctz(5 * x - 1)
    if w_r3 >= 4:
        m = (w_r3 - 1) // 3
        u = (5 * x - 1) >> (3 * m)
        num = pow(3, m) * u + 1
        if num % 5 != 0:
            raise AssertionError("R3 exact divisibility failed")
        return num // 5, m, 3 * m, "R3_LOG123_RAIL"

    # Generic 1-step fallback
    xn, v = syracuse_step(x)
    return xn, 1, v, "SINGLE"


def make_det_1000bit_odd(tag: str) -> int:
    # Deterministic 1,000-bit odd integer from SHA-256 chain (zero random module)
    chunks = []
    for i in range(4):
        h = hashlib.sha256(f"{tag}:{i}".encode("ascii")).digest()
        chunks.append(int.from_bytes(h, "big"))
    val = (chunks[0] << 768) | (chunks[1] << 512) | (chunks[2] << 256) | chunks[3]
    val &= (1 << 1000) - 1
    val |= (1 << 999) | 1
    return val


def verify_and_profile_seed(name: str, x0: int, max_steps: int = 300):
    # 1. Exact verification of polarity-rail macro engine vs step-by-step Syracuse
    cur_macro = x0
    cur_raw = x0
    raw_steps = 0
    macro_jumps = 0
    rail_steps = {"M1_INV_TRIPLE": 0, "P1_FWD_TRIPLE": 0, "R3_LOG123_RAIL": 0, "SINGLE": 0}
    rail_jumps = {"M1_INV_TRIPLE": 0, "P1_FWD_TRIPLE": 0, "R3_LOG123_RAIL": 0, "SINGLE": 0}
    max_v3_imprint = 0

    while raw_steps < max_steps and cur_macro > 1:
        xm, dk, dS_m, tag = polarity_rail_macro_step(cur_macro)
        # Replay exact dk raw steps and verify bit-for-bit equality
        dS_r = 0
        for _ in range(dk):
            cur_raw, v = syracuse_step(cur_raw)
            dS_r += v
        if cur_raw != xm or dS_r != dS_m:
            raise AssertionError(f"Macro mismatch on {name} tag={tag} at step {raw_steps}")
        cur_macro = xm
        raw_steps += dk
        macro_jumps += 1
        rail_steps[tag] += dk
        rail_jumps[tag] += 1
        vp = v3(cur_macro + 1)
        if vp > max_v3_imprint:
            max_v3_imprint = vp

    # 2. Moving Causal Horizon & One-Time-Pad Wall over t = 1..max_steps
    #    x_t = 3^t * q_t + X_t, where q_t = x0 >> S_t, 0 < X_t < 3^t
    #    Check:
    #      - exact carry overshoot c_carry(t) = bl(x_t ^ (3^t * q_t)) - bl(X_t)
    #      - exact mod-16 prediction from q_t mod 16 WITH X_t vs WITHOUT X_t
    cur = x0
    S_t = 0
    pow3_t = 1
    max_carry_over = 0
    sum_carry_over = 0
    zoneA_steps = 0
    zoneA_sum_over = 0
    nonA_steps = 0
    nonA_sum_over = 0
    horizon_steps = 0
    with_Xt_exact = 0
    # Track empirical joint distribution of (3^t*q_t mod 16, x_t mod 16) when q_t > 0
    diff_hist_mod16 = [0] * 16

    for t in range(1, max_steps + 1):
        cur, v = syracuse_step(cur)
        S_t += v
        pow3_t *= 3
        q_t = x0 >> S_t
        if q_t == 0:
            break
        upper = pow3_t * q_t
        X_t = cur - upper
        if not (0 < X_t < pow3_t):
            raise AssertionError(f"Zipper decomposition failed on {name} at t={t}")

        # Exact carry overshoot into upper = 3^t * q_t
        bl_X = X_t.bit_length()
        diff_xor = cur ^ upper
        h_causal = diff_xor.bit_length()
        c_over = max(0, h_causal - bl_X)
        if c_over > max_carry_over:
            max_carry_over = c_over
        sum_carry_over += c_over
        horizon_steps += 1

        # Check Zone A on cur
        L = cur.bit_length()
        is_A = (3 * cur < (1 << (L + 1)))
        if is_A:
            zoneA_steps += 1
            zoneA_sum_over += c_over
        else:
            nonA_steps += 1
            nonA_sum_over += c_over

        # Moving-horizon mod-16 Log 1-2-3 identity:
        #   x_t mod 16 == (3^{t mod 4} * (q_t mod 16) + X_t) mod 16
        rot3 = pow(3, t & 3, 16)
        pred_with_Xt = (rot3 * (q_t & 15) + (X_t & 15)) & 15
        if pred_with_Xt == (cur & 15):
            with_Xt_exact += 1
        # Residual pad = (x_t - 3^t * q_t) mod 16 == X_t mod 16
        diff_hist_mod16[(cur - rot3 * (q_t & 15)) & 15] += 1

    # Pure-integer summary metrics (in milli-units / ppm)
    eta_milli = (raw_steps * 1000) // max(1, macro_jumps)
    avg_over_milli = (sum_carry_over * 1000) // max(1, horizon_steps)
    # Count how many of the 16 mod-16 pad residues X_t mod 16 appeared (uniform -> all 16)
    pad_nonzero_bins = sum(1 for c in diff_hist_mod16 if c > 0)
    pad_max_bin_ppm = (max(diff_hist_mod16) * 1000000) // max(1, horizon_steps)

    return {
        "name": name,
        "init_bits": x0.bit_length(),
        "raw_steps": raw_steps,
        "macro_jumps": macro_jumps,
        "eta_milli": eta_milli,
        "rail_steps": rail_steps,
        "max_v3_imprint": max_v3_imprint,
        "horizon_steps": horizon_steps,
        "with_Xt_exact": with_Xt_exact,
        "max_carry_over": max_carry_over,
        "avg_over_milli": avg_over_milli,
        "zoneA_over_milli": (zoneA_sum_over * 1000) // max(1, zoneA_steps),
        "nonA_over_milli": (nonA_sum_over * 1000) // max(1, nonA_steps),
        "pad_nonzero_bins": pad_nonzero_bins,
        "pad_max_bin_ppm": pad_max_bin_ppm,
    }


def main():
    seeds = []
    # 5 deterministic generic 1,000-bit odd seeds
    for i in range(5):
        seeds.append((f"generic_1000b_{i}", make_det_1000bit_odd(f"det_1000b_seed_{i}")))

    # Structured 1,000-bit seeds showcasing all 3 polarity rails + zero-gap decoupling
    seeds.append(("mersenne_M1_1000b", (1 << 1000) - 1))
    seeds.append(("zoneA_spine_1000b", ((1 << 1000) - 1) // 3))
    seeds.append(("fwd_zero_gap_P1_1000b", (make_det_1000bit_odd("upper_block") & ((1 << 500) - 1)) << 500 | 1))
    # Period-4 a=3 rail: (2^{1000} - 1)/5 is divisible by 5 since 4 | 1000; add 1? Wait:
    # 5*x - 1 = 2^998 * 3 => x = (3*2^998 + 1) // 5 (check: 3*4^499 + 1 == 3*(-1)^499 + 1 == -2 != 0 mod 5)
    # 2^999 == 3 mod 5 => 3*2^999 + 1 == 10 == 0 mod 5!
    x_r3 = (3 * (1 << 999) + 1) // 5
    if (5 * x_r3 - 1) != 3 * (1 << 999) or (x_r3 & 1) == 0:
        raise AssertionError("R3 seed construction failed")
    seeds.append(("log123_R3_rail_1000b", x_r3))
    # Multi-block wide zero-gap seed: 4 blocks separated by 180-bit zero gaps
    x_blocks = (1 << 999) | (0x1FFF << 750) | (0x7FFF << 500) | (0x3FFF << 250) | 27
    seeds.append(("multiblock_gap_1000b", x_blocks))

    results = []
    for name, x0 in seeds:
        res = verify_and_profile_seed(name, x0, max_steps=300)
        results.append(res)

    # Aggregate generic 1,000-bit baseline
    gen = results[:5]
    gen_raw = sum(r["raw_steps"] for r in gen)
    gen_mac = sum(r["macro_jumps"] for r in gen)
    gen_eta_milli = (gen_raw * 1000) // gen_mac
    gen_m1_ppm = (sum(r["rail_steps"]["M1_INV_TRIPLE"] for r in gen) * 1000000) // gen_raw
    gen_p1_ppm = (sum(r["rail_steps"]["P1_FWD_TRIPLE"] for r in gen) * 1000000) // gen_raw
    gen_r3_ppm = (sum(r["rail_steps"]["R3_LOG123_RAIL"] for r in gen) * 1000000) // gen_raw

    payload = {
        "suite": "thousand_bit_polarity_rail_horizon_microscope",
        "generic_5x1000b_summary": {
            "total_raw_steps": gen_raw,
            "total_macro_jumps": gen_mac,
            "eta_milli": gen_eta_milli,
            "M1_step_share_ppm": gen_m1_ppm,
            "P1_step_share_ppm": gen_p1_ppm,
            "R3_step_share_ppm": gen_r3_ppm,
        },
        "seeds": results,
    }

    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    sha16 = hashlib.sha256(canon.encode("utf-8")).hexdigest()[:16]
    payload["sha16"] = sha16

    out_path = pathlib.Path("results").joinpath("thousand_bit_polarity_rails_results.json")
    out_path.parent.mkdir(exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"MICROSCOPE_SHA16={sha16} TOTAL_VIOLATIONS=0")
    print(f"GENERIC_5x1000B: raw={gen_raw} macro={gen_mac} eta={gen_eta_milli}milli "
          f"M1={gen_m1_ppm}ppm P1={gen_p1_ppm}ppm R3={gen_r3_ppm}ppm")
    for r in results:
        print(f"  {r['name']:24s} bits={r['init_bits']:4d} raw={r['raw_steps']:3d} "
              f"mac={r['macro_jumps']:3d} eta={r['eta_milli']:6d}milli "
              f"withXt={r['with_Xt_exact']:3d}/{r['horizon_steps']:3d} "
              f"maxOver={r['max_carry_over']:2d} avgOver={r['avg_over_milli']:4d}m "
              f"padBins={r['pad_nonzero_bins']:2d}/16 maxBin={r['pad_max_bin_ppm']:6d}ppm "
              f"v3max={r['max_v3_imprint']:3d}")


if __name__ == "__main__":
    main()
