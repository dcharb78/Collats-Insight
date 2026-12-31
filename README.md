# Structural Notes & Pure-`Init` Lean 4 Proofs for Collatz Loops, Boolean Tensor Contraction, and Finite-Window Survival Bounds

This self-contained repository shares a focused set of **zero-import Pure-`Init` Lean 4.29 theorems** (`5` modules, `15/15` axiom-checked theorems strictly `[propext, Quot.sound]`, zero `Mathlib` / `sorry` / `axiom` / `Classical.choice` / `native_decide`) and **zero-dependency pure-integer Python verifiers** (`FLOATS=0, TRUE_DIVS=0, RAND=0`) that directly complement recent frontier work on:

- **Weighted survival-count / halving-deficit inequalities** (`3,250` / `9,000` odd steps),
- **Boolean tensor contraction** for peak-free loop search,
- **`111`-free (`7 mod 8`-avoiding) loop bounds**, **left-aligned `36 × 4` binary signatures** on the `337` quadrillion convergent, and **backward `in_deg ≤ 1` reductions**, and
- The exact **closed-top finiteness wall** separating density bounds from a proof against runaways.

> **Scope & Honesty Note:** This is *not* a claim to compete with GPU-scale density bounds (`1/2^{38,053}`) or `30.98`-quadrillion convergent sieves. It packages concrete structural constraints, pruning tricks, and exact Lean-verified mechanisms that plug directly into those searches — plus a crisp diagnosis of why purely `2`-adic / finite-horizon halving inequalities cannot rule out runaways without a closed-top boundary condition.

---

## Quick Map: What Connects & Why It Helps

| Frontier Target | Our Concrete Tool / Finding | Proof / Verification | Why It Helps |
|---|---|---|---|
| **Weighted survival counts (`3,250` / `9,000` odd steps)** | Minimal-counterexample **`v₂ = 2` gate** (`rearm_all_h0`) + **`later_rescue`-safe valuation deduplication** | [`ProofsDpAncestryGateAndSpacingLaw.lean`](lean/ProofsDpAncestryGateAndSpacingLaw.lean), [`verify_rearm_dp_and_closed_top_wall.py`](scripts/verify_rearm_dp_and_closed_top_wall.py) | Cuts open-ended `L = 25` DP lifts by **`−79.87%` to `−82.32%`** and `L = 10` counted words by **`−86.39%`** (`10,962 → 1,492`) with zero loss of soundness for a minimal counterexample. |
| **Boolean tensor contraction loop search** | **Zero-branching odd-multiplier carry bond** + **`"00"` zero-carry firewall** + **Closed-MSB `Zone A ⟺ T_top = S_m` solid-`"1"`-wall** | [`KroneckerBlockTensorAndBhattExchangeLaw.lean`](lean/KroneckerBlockTensorAndBhattExchangeLaw.lean), [`ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean`](lean/ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean), [`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean) | Fixed-valuation bit-slice contraction has branching factor `1` (discovers `3x−1` `n=5, 17` and `5x+1` `n=13, 17` with zero start enumeration); the closed-MSB `Zone A` wall prunes open-top `2`-adic ghost states (`0%` violations on closed-top `3x+1` vs `32.1%` on open-top `2`-adic escapers and `89.7%–100%` on `3x−1`). |
| **`111`-free (`7 mod 8`-avoiding) loops (`> 10⁴¹`)** | Exact **`mod 64` `-5` funnel** + `min(S/k) = 3/2` automaton lock | [`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean) Thm 1, [`verify_avoid111_tensor_36x4_and_backward.py`](scripts/verify_avoid111_tensor_36x4_and_backward.py) | Proves avoiding `7 mod 8` eliminates consecutive `v₂ = 1` steps and funnels `11 mod 16` into `4` exact `mod 64` classes (only `59 ≡ −5 mod 64` climbs, trapping orbits on the `-5 ↔ -7` shadow), crushing `L = 48` surviving parity words by **`601,605,669×`** (`995.66B → 1,655`). |
| **`36 × 4` left-aligned fingerprint on `337Q` (`q₃₃`)** | **Diagonal `2`-bit Single Rung trit decoder** + exact `3³⁵ < q₃₃ < 3³⁶`, `2⁵⁷ < 3³⁶ < 2⁵⁸` scale | [`DoubleHelixRungDiagonalAndZipperLaw.lean`](lean/DoubleHelixRungDiagonalAndZipperLaw.lean), [`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean) Thm 2 | Explains *why* `36 = ⌈log₃(q₃₃)⌉` and columns `57–59` (`36·log₂ 3 = 57.06`): `2` top bits per step decode exact base-`3` trits (`⌊4x_i/2^S⌋ = ⌊4X/3^r⌋`). On a live `72`-bit orbit, col `2` alone collides (`37/44`), while adding cols `57–59` resolves `44/44` (`100%`). |
| **Backward `in_deg ≤ 1` reduction** | Exact spine-core **`v₂ ∈ {1, 2}` uniqueness** vs **`v₂ ≥ 3` loop-edge witnesses** | [`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean) Thm 3, [`verify_avoid111_tensor_36x4_and_backward.py`](scripts/verify_avoid111_tensor_36x4_and_backward.py) | Quotienting `T(4x + 1) = T(x)` gives exact `in_deg ≤ 1`, but `3x−1` (`91 → 17, v₂ = 3`) and `5x+1` (`83 → 13, v₂ = 5`) prove naive `v₂ ∈ {1, 2}` pruning breaks `v₂ ≥ 3` cycle edges — pinning down the exact constraint any loop-preserving `in_deg ≤ 1` map must overcome. |
| **"Grand unification" against runaways** | **Closed-top shell flux `F_r = 0`** (`T_shell`) + **`3`-adic stabilizer `c^(3)_k = n₀`** | [`ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean`](lean/ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean) Thms 2–3 + open `Prop` targets | Explains why finite-horizon density / halving-deficit bounds push finite records (`2⁷¹ → 2⁷⁶ → 2⁴⁶²`) yet cannot kill runaways (`2`-adic escapers of dim `H₂(log₃ 2) ≈ 0.95` match every local halving frequency), and isolates the exact closed-top `F_r = 0` mechanism that collapses them. |

---

## 1. Sharpening Weighted Survival-Count & Halving-Deficit Bounds

### The Minimal-Counterexample `v₂ = 2` Gate (`rearm_all_h0`)
Suppose `n` is a putative **smallest counterexample** to Collatz convergence (every odd `m < n` reaches `1`). At *any* odd state `x < 2n + 1` on the orbit of `n`:
- Writing `x = q·2^r − 1` (`r = v₂(x + 1)`), the first halving count `v > 1` after leaving `x` **cannot satisfy `v ≥ 3`** — it **must equal `2`**.
- **Why** (formalized in [`ProofsDpAncestryGateAndSpacingLaw.lean`](lean/ProofsDpAncestryGateAndSpacingLaw.lean), Thm 1):
  - If `r = 1` and `v ≥ 3`, then `x' = (x − 1)/4 < n` is odd and satisfies `4(3x' + 1) = 3x + 1`, so `T(x') = T(x)`.
  - If `r ≥ 2` and `4 ∣ (3^r q − 1)` (the `v ≥ 3` drop at the end of the climb), then `x' = (x − 1)/2 < n` is odd and merges into the exact same step after `r − 1` odd climbs (`3((3^{r−1}q − 1)/2) + 1 = (3^r q − 1)/2`).

### Plugging `rearm_all_h0` + `later_rescue`-Safe Dedup Into Deficit-Window DP
In a deficit-window survival DP over phase intervals `b_0..b_L`:
1. **Interior re-arming (`rearm_all_h0`):** Whenever the deficit returns to `h = 0` at an interior step `j < L` (guaranteed `x_j < 2n + 1` outside a tiny conservative guard set `|E_guard|`, which is `0` at `N₀ ≥ 2⁶⁸`), we re-arm the `v ≥ 3` prohibition until the next `v = 2` step.
2. **`later_rescue`-safe deduplication:** Different beat-word phases produce identical valuation tuples `(v₀, ..., v_{L−1})`. Deduplicating by `(v₀, ..., v_{L−1})` *after* filtering `rearm_all_h0` (critical because some tuples fail `rearm_all_h0` at their minimal baseline cost `d` yet pass at a slightly larger `d` — the `"later_rescue"` hazard!) yields massive compression:

| Window Test (`verify_rearm_dp_and_closed_top_wall.py`) | Baseline | With `rearm_all_h0` (+ Safe Dedup for `L = 7..10`) | Reduction |
|---|---:|---:|---:|
| Open-ended lifts `L = 25, r = 13` | `441,075,744` | **`77,975,222`** | **`−82.32%`** |
| Open-ended lifts `L = 25, r = 14` | `930,781,122` | **`174,291,171`** | **`−81.27%`** |
| Open-ended lifts `L = 25, r = 15` | `1,883,049,761` | **`379,022,707`** | **`−79.87%`** |
| Packed word count `L = 7` (`19` rescues) | `575` | **`126`** | **`−78.09%`** |
| Packed word count `L = 8` (`44` rescues) | `1,469` | **`254`** | **`−82.71%`** |
| Packed word count `L = 9` (`128` rescues) | `4,141` | **`712`** | **`−82.81%`** |
| Packed word count `L = 10` (`302` rescues) | `10,962` | **`1,492`** | **`−86.39%`** |

*(Exact brute-force height-list cross-check passes `100%` for `L = 1..6`.)*

---

## 2. Strengthening Boolean Tensor Contraction for Loop Search

### A. Zero-Branching Bit-Slice Carry Bond
For any odd multiplier `m` (`3x+1`, `3x−1`, `5x+1`), signed carry `c ∈ ℤ`, and target output bit `t ∈ {0, 1}`, [`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean) (Thm 2) proves `(m·b + c) % 2 = t` has a **unique** solution `b ∈ {0, 1}`.

Consequently, for any fixed cycle valuation word `(v₀, ..., v_{W−1})`, contracting the `W`-step cycle equations bit-by-bit (`j = 0, 1, ..., B`) has **branching factor `1`**:
- `x_t[0] = 1` (odd), `c_t = (m + b_add) >> 1`.
- For `j ≥ 1`: `target = 0` if `j < v_t`, else `x_{(t+1) mod W}[j − v_t]`; then `b = (target ^ c_t) & 1`, `c_t' = (m·b + c_t) >> 1`.
- A genuine positive integer cycle of bit-width `≤ B` exists **iff** the closed-top boundary terminates cleanly (`c_t = 0` and `x_t[j] = 0` above bit `B`).

In [`verify_avoid111_tensor_36x4_and_backward.py`](scripts/verify_avoid111_tensor_36x4_and_backward.py), scanning `3,282` canonical words (`W = 1..7`, `B = 12` bits) with **zero starting-number enumeration**:
- **`3x + 1`:** `0` nontrivial cycles (`0` violations of the `Zone A` wall below).
- **`3x − 1`:** directly discovers **`[1, 5, 17]`** (`n = 5` at `W = 2`, `n = 17` at `W = 7`).
- **`5x + 1`** (`W = 1..5`): directly discovers **`[1, 13, 17]`**.

### B. `"00"` Zero-Carry Firewalls & The Closed-MSB Solid-`"1"`-Wall (`Zone A ⟺ T_top = S_m`)
When contracting tensors with *unknown* valuations, intermediate states explode because **open-top `2`-adic solutions** (infinite upper bits) satisfy all local LSB carry equations. Two exact Lean-verified constraints prune the top boundary:
1. **`"00"` zero-carry decoupling** ([`KroneckerBlockTensorAndBhattExchangeLaw.lean`](lean/KroneckerBlockTensorAndBhattExchangeLaw.lean), Thm 1): At any `"00"` bit-pair `(k, k+1)` (`x = H·2^{k+2} + L`, `L < 2^k`), `3x + 1 = (3H)·2^{k+2} + (3L + 1)` splits cleanly into an upper **DARK** `3H` lane (`c_in = 0`) and lower **LIT** `3L + 1` lane (`c_in = 1`).
2. **Closed-MSB `Zone A ⟺ T_top = S_m` solid-`"1"`-wall** ([`ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean`](lean/ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean), Thm 1): Splitting any odd `x` at its **highest** `"00"` pair `(q, q+1)` (`x = T·2^{q+2} + R`, `R < 2^q`, `T` odd `"00"`-free):
   $$x \in \mathrm{Zone\ A}\ (3x + 1 < 2^{L+1}) \iff (\text{has }\mathtt{"00"}) \;\wedge\; T = S_m = \frac{4^m - 1}{3}.$$
   At **`100%`** of `Zone A` steps on closed-top `3x + 1`, the highest `"00"` firewall **never breaches** (`v₂(3x+1) ≤ q + 1`) and the next odd integer `x'` is forced to begin with **`≥ 2m` consecutive leading `1`-bits** (`leading_ones(x') ≥ 2m`).
   - Verified across all `8,192/8,192` odd `< 2¹⁴` (`2,724` `Zone A`, `0` violations) and `0` violations on closed-top `3x + 1` climbing windows, whereas open-top `2`-adic escaping streams suffer **`32.08%`** violations (`51/159`) and `3x − 1` fails **`89.7%–100%`**.

---

## 3. Exact Mechanisms Behind `111`-Free Loops, `36 × 4` Signatures & Backward `in_deg ≤ 1`

1. **`111`-Free (`7 mod 8`-Avoiding) `mod 64` `-5` Funnel** ([`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean), Thm 1):
   - Avoiding `7 mod 8` (`111` in binary, equivalent to avoiding `"111"` in the shortcut parity vector) forbids consecutive `v₂ = 1` steps (`x ≡ 3 mod 8 ⇒ y₁ ≡ 1 mod 4`).
   - `x ≡ 3 mod 16` strictly drops (`v₂ ≥ 3`), and `x ≡ 11 mod 16` (`v₁ = 1, v₂ = 2`) splits cleanly `mod 64`:
     - `11 mod 64`: `y₂ ≡ 5 mod 8`, `v₃ ≥ 3` → strict drop (`y₃ < x`);
     - `43 mod 64`: `y₂ ≡ 1 mod 8`, `v₃ = 2` → strict drop (`y₃ < x`);
     - `27 mod 64`: `y₂ ≡ 7 mod 8` → hits forbidden `111`;
     - **`59 mod 64` (`≡ −5 mod 64`)**: `y₂ ≡ 3 mod 8`, `v₃ = 1` → **unique surviving climb lane**.
   - Exact Bellman-Ford on `mod 2^m` (`m = 3..8`) confirms `min(S/k) = 3/2` (attained uniquely by the `-5 ↔ -7` `2`-adic cycle), cutting climbing headroom from `0.585` to `0.085` bits/odd step and crushing `L = 48` surviving non-dipping parity words from **`995,657,382,851`** to **`1,655`** (**`601,605,669×`** suppression).

2. **`36 × 4` Left-Aligned Signature & `30.98Q` Convergent Identity** ([`DoubleHelixRungDiagonalAndZipperLaw.lean`](lean/DoubleHelixRungDiagonalAndZipperLaw.lean) + [`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean), Thm 2):
   - The `30,982,028,063,327,634` minimum loop bound is the exact `log₂ 3` semiconvergent `(p₃₁ + q₃₁) + (p₃₂ + q₃₂)` inside partial quotient `a₃₃ = 20`, leading up to convergent `i = 33` (`q₃₃ = 130,441,933,147,714,940`, `tot = 337,187,505,708,419,087`).
   - Kernel-verified: **`3³⁵ < q₃₃ < 3³⁶`** (`36 = ⌈log₃(q₃₃)⌉`) and **`2⁵⁷ < 3³⁶ < 2⁵⁸`** (`36·log₂ 3 = 57.06`). By our diagonal `2`-bit Single Rung theorem (`⌊4x_i/2^S⌋ = ⌊4X/3^r⌋`), `2` top bits per step decode exact base-`3` trits — and on a live `72`-bit orbit (`44` windows `≥ 60` bits), column `2` alone has `7` collisions (`37/44`), while adding columns `57, 58, 59` achieves **`44/44` (`100%`) uniqueness**.

3. **Backward `in_deg ≤ 1` Spine-Core Dichotomy** ([`Avoid111ClosedTopTensorAndN37K2Law.lean`](lean/Avoid111ClosedTopTensorAndN37K2Law.lean), Thm 3):
   - Restricting Syracuse predecessors to `v₂ ∈ {1, 2}` (quotienting `T(4x + 1) = T(x)`) gives exact `in_deg ≤ 1` (`0` for `y ≡ 0 mod 3`, `1` otherwise), but explicit `v₂ ≥ 3` loop-edge witnesses (`3x−1` `91 → 17` at `v₂ = 3`; `5x+1` `83 → 13` at `v₂ = 5`) confirm naive `v₂ ∈ {1, 2}` pruning breaks loop edges — meaning any loop-preserving `in_deg ≤ 1` rule must encode global orbit/phase selection or operate on a re-indexed state space.

---

## 4. The "Grand Unification" Wall Against Runaways (`F_r = 0` Closed-Top Finiteness)

Finite-horizon inequalities on weighted waiting counts (`3,250` odd steps) or halving deficits (`9,000` odd steps) can simultaneously push **finite** density (`1/2^{38,053}`), **finite** verification (`2⁷⁶` / `2⁴⁶²`), and **finite** minimum loop length (`200Q` / `10^{139}`).

However, Spitzer's ballot recurrence (`B_n ≍ ρ^n / n^{3/2}`, `ρ = 2^{H₂(log₃ 2)−1}`) and explicit Bernoulli-balanced escaping `2`-adic streams (`dim = H₂(log₃ 2) ≈ 0.949956`) show that **no local/finite-horizon halving-deficit inequality can rule out runaways on its own** — even at density `1/2^{1,000,000}`.

To unify loops and runaways, an inequality must explicitly inject **closed-top finiteness** once `S_k ≥ bitlen(n₀)` (`q_k = ⌊n₀/2^{S_k}⌋ = 0`):
- **Self-feeding shell operator `T_shell` & zero top-boundary flux `F_r = 0`** ([`ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean`](lean/ClosedTopZoneASpineWallShellFluxAndDFreshLaw.lean), Thm 2): Re-anchoring at `O_r` and stepping until `dS_r ≥ bitlen(O_r)` yields `O_{r+1} = (C_r · 2^{−dS_r}) mod 3^{dk_r}` with open-vs-closed flux `F_r = 3^{k_{r+1}} δ_r`. Setting `F_r = 0` collapses large closed-top states (`3⁶⁴ − 2`: `0/10` surviving shells) while `5x + 1` (`7`: `5/6`) and `3x − 1` (`5`: `5/6`) sustain survival.
- **Monotone `3`-adic stabilizer `c^(3)_k` + canceled debt `0 < R_k < 1` + break-step cap `2^(∑ v_b) < 2·6^D`** (Thm 3): Locks permanently at `c^(3)_k = n₀` for finite integers (vs unbounded jumps on `2`-adic escapers) and formalizes the exact remaining `[OPEN]` converse targets as kernel-typed Lean `Prop`s (`NoInfiniteSurvivingClosedTopShellChain` and `NoStabilizedC3ClosedTopJ0Forever`).

---

## 5. Verify Everything Locally (`< 10s`)

Requires only `lean` (tested on Lean `4.29`, zero `Mathlib` / `lake` downloads needed) and `python3` (stdlib only):

```bash
chmod +x verify.sh
./verify.sh
```

`verify.sh` checks:
1. Lean hygiene across all `5` files (`0` `import`, `Mathlib`, `Std`, `sorry`, `axiom`, `native_decide`, `Classical.choice`).
2. `lean -DwarningAsError=true` compilation and exact axiom audit (`15/15` theorems strictly `[propext, Quot.sound]`).
3. Python AST purity (`FLOATS=0, TRUE_DIVS=0, RAND=0`).
4. `2×` deterministic SHA-256 replay of both Python scripts with `TOTAL_VIOLATIONS=0`.

---

## Attributions
- Terence Tao (2019/2022), *Almost all orbits of the Collatz map attain almost bounded values*, Forum of Mathematics, Pi.
- Shalom Eliahou (1993), Christian Hercher (2023), David Bařina (2025) — continued-fraction cycle bounds and verification heights.
- Mira Cult (`density-zero-modification.md`, `collatz-30`) — Spitzer ballot lower bound and backward carry-tile framing.
