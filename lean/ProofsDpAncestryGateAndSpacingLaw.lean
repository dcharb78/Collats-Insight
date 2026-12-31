/-
  ProofsDpAncestryGateAndSpacingLaw.lean
  Pure `Init` Lean 4.29.0-rc6 formalization (0 Mathlib, 0 `sorry`, 0 `native_decide`,
  0 custom axioms, strictly ⊆ [propext, Quot.sound]).

  Round #25 (Move #1 — Cross-Repo Fusion):
  Formalizes three core pillars for Collatz minimal-counterexample pruning and deficit-window DP:
    1. `ancestry_minimal_counterexample_first_v2_eq_two_law`
       (WholeReview/Expansion/Ancestry.md):
       For any odd `x < 2 * n + 1` with `x + 1 = 2^r * q` (`q` odd):
       - Branch `r = 1`: if `8 ∣ 3 * x + 1`, then `x' = (x - 1) / 4 < n` is odd and
         supplies the exact same next odd target via `4 * (3 * x' + 1) = 3 * x + 1`.
       - Branch `r ≥ 2`: `x' = (x - 1) / 2 < n` is odd, `x' + 1 = 2^(r - 1) * q`,
         `2 ∣ 3^(r - 1) * q - 1`, and `3 * ((3^(r - 1) * q - 1) / 2) + 1 = (3^r * q - 1) / 2`.
       Note: `2` is strictly the binary shift/reflection carrier (never prime).

    2. `proofs_scale_transport_and_quotient_law`
       (Proofs.md §1, ObserverTransport.lean):
       Direct inductive proof for the shortcut map `T`:
         `∀ k x a : Nat, shortcutIter k x < 3 ^ shortcutOddCount k x * a ↔ x < 2 ^ k * a`
       and exact quotient equality:
         `∀ k x : Nat, shortcutIter k x / 3 ^ shortcutOddCount k x = x / 2 ^ k`.

    3. `deficit_carry_and_window_counting_skeleton_law`
       (Proofs.md §2, Eq (1) and Eq (2)):
       - Eq (1): `12 * C_W + H * 3^W ≤ 12 * U_W` for any prefix step list of `(p_i, b_i)`
         satisfying `p_i ≤ 2^{b_i}`, `3^i < 2^{b_i + 1}`, and `p_i < 2^{b_i} → 2 * p_i ≤ 2^{b_i}`.
       - Eq (2): `r * (W - L) ≤ (L - 1 + 2 * r) * H + shortfallSum B r` for any zero-ended
         window charge list `cs` with `W - L ≤ cs.length + 2 * H`, `sumList cs ≤ (L - 1) * H`,
         and `∀ d < r, countEq d cs ≤ B d`.
-/

namespace ProofsDpAncestryGateAndSpacingLaw

-- ============================================================================
-- Theorem 1: WholeReview/Expansion/Ancestry.md Minimal-Counterexample Gate
-- ============================================================================

private theorem pow3_pos (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide)

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

private theorem two_dvd_three_pow_mul_odd_sub_one (m q : Nat) (hq : q % 2 = 1) :
    2 ∣ 3 ^ m * q - 1 := by
  have h3_odd : ∀ k : Nat, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hprod_odd : (3 ^ m * q) % 2 = 1 := by
    rw [Nat.mul_mod, h3_odd m, hq]
  have hpos : 1 ≤ 3 ^ m * q := Nat.mul_le_mul (pow3_pos m) (by
    have h1 : 1 ≤ q := by
      cases q with
      | zero => simp at hq
      | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
    exact h1)
  have hmod0 : (3 ^ m * q - 1) % 2 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero hmod0

private theorem mul_three_pow_pred (r q : Nat) (hr : 2 ≤ r) :
    3 * (3 ^ (r - 1) * q) = 3 ^ r * q := by
  have hr_eq : (r - 1) + 1 = r := by omega
  calc
    3 * (3 ^ (r - 1) * q) = (3 ^ (r - 1) * 3) * q := by ac_rfl
    _ = 3 ^ ((r - 1) + 1) * q := by rw [Nat.pow_succ]
    _ = 3 ^ r * q := by rw [hr_eq]

theorem ancestry_minimal_counterexample_first_v2_eq_two_law :
    (∀ x n : Nat, 1 ≤ n → x % 2 = 1 → x < 2 * n + 1 → 8 ∣ 3 * x + 1 →
      (x - 1) / 4 < n ∧
      (x - 1) / 4 % 2 = 1 ∧
      4 * (3 * ((x - 1) / 4) + 1) = 3 * x + 1) ∧
    (∀ r q n : Nat, 2 ≤ r → q % 2 = 1 → 4 ∣ 3 ^ r * q - 1 → 2 ^ r * q - 1 < 2 * n + 1 →
      let x := 2 ^ r * q - 1
      let x' := (x - 1) / 2
      x' < n ∧
      x' % 2 = 1 ∧
      x' + 1 = 2 ^ (r - 1) * q ∧
      2 ∣ 3 ^ (r - 1) * q - 1 ∧
      ((3 ^ (r - 1) * q - 1) / 2) % 2 = 1 ∧
      2 ∣ (3 ^ r * q - 1) / 2 ∧
      3 * ((3 ^ (r - 1) * q - 1) / 2) + 1 = (3 ^ r * q - 1) / 2) := by
  constructor
  · intro x n _hn hodd hlt hdvd
    rcases hdvd with ⟨k, hk⟩
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  · intro r q n hr hq hdvd4 hlt
    dsimp only
    have h2r_ge4 : 4 ≤ 2 ^ r := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hr
      simpa using hp
    have hq_ge1 : 1 ≤ q := by omega
    have h2rq_ge4 : 4 ≤ 2 ^ r * q := by
      calc 4 = 4 * 1 := by omega
      _ ≤ 2 ^ r * q := Nat.mul_le_mul h2r_ge4 hq_ge1
    have hpred_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have hr_eq : (r - 1) + 1 = r := by omega
      calc 2 ^ r = 2 ^ ((r - 1) + 1) := by rw [hr_eq]
      _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
      _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
    have h2r_prev_ge2 : 2 ≤ 2 ^ (r - 1) := by
      have h1 : 1 ≤ r - 1 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h1
      simpa using hp
    have hprev_ge2 : 2 ≤ 2 ^ (r - 1) * q := by
      calc 2 = 2 * 1 := by omega
      _ ≤ 2 ^ (r - 1) * q := Nat.mul_le_mul h2r_prev_ge2 hq_ge1
    have hx_sub : (2 ^ r * q - 1) - 1 = 2 * (2 ^ (r - 1) * q - 1) := by
      have hmul : 2 ^ r * q = 2 * (2 ^ (r - 1) * q) := by rw [hpred_eq]; ac_rfl
      rw [hmul]
      omega
    have hx'_eq : ((2 ^ r * q - 1) - 1) / 2 = 2 ^ (r - 1) * q - 1 := by
      rw [hx_sub]
      omega
    have h2_dvd_prev : 2 ∣ 2 ^ (r - 1) * q := by
      have hr2 : (r - 2) + 1 = r - 1 := by omega
      refine ⟨2 ^ (r - 2) * q, ?_⟩
      calc 2 ^ (r - 1) * q = 2 ^ ((r - 2) + 1) * q := by rw [hr2]
      _ = (2 ^ (r - 2) * 2) * q := by rw [Nat.pow_succ]
      _ = 2 * (2 ^ (r - 2) * q) := by ac_rfl
    rcases h2_dvd_prev with ⟨m, hm⟩
    have hx'_odd : ((2 ^ r * q - 1) - 1) / 2 % 2 = 1 := by
      rw [hx'_eq, hm]
      omega
    have hx'_lt : ((2 ^ r * q - 1) - 1) / 2 < n := by
      have hmul : 2 ^ r * q = 2 * (2 ^ (r - 1) * q) := by rw [hpred_eq]; ac_rfl
      rw [hx'_eq]
      omega
    have hx'_p1 : ((2 ^ r * q - 1) - 1) / 2 + 1 = 2 ^ (r - 1) * q := by
      rw [hx'_eq]
      omega
    have hdvd_3prev : 2 ∣ 3 ^ (r - 1) * q - 1 := two_dvd_three_pow_mul_odd_sub_one (r - 1) q hq
    have h3_extra :
        ((3 ^ (r - 1) * q - 1) / 2) % 2 = 1 ∧
        2 ∣ (3 ^ r * q - 1) / 2 ∧
        3 * ((3 ^ (r - 1) * q - 1) / 2) + 1 = (3 ^ r * q - 1) / 2 := by
      rcases hdvd_3prev with ⟨t, ht⟩
      rcases hdvd4 with ⟨u, hu⟩
      have hhalf : (3 ^ (r - 1) * q - 1) / 2 = t := by omega
      have h3prev_ge1 : 1 ≤ 3 ^ (r - 1) * q := Nat.mul_le_mul (pow3_pos (r - 1)) hq_ge1
      have h3prev_eq : 3 ^ (r - 1) * q = 2 * t + 1 := by omega
      have h3r_eq : 3 ^ r * q = 2 * (3 * t + 1) + 1 := by
        rw [← mul_three_pow_pred r q hr, h3prev_eq]
        omega
      have ht_odd : t % 2 = 1 := by omega
      have h2_dvd_half : 2 ∣ (3 ^ r * q - 1) / 2 := by
        refine ⟨u, ?_⟩
        omega
      refine ⟨?_, h2_dvd_half, ?_⟩
      · rw [hhalf]; exact ht_odd
      · rw [hhalf, h3r_eq]; omega
    exact ⟨hx'_lt, hx'_odd, hx'_p1, hdvd_3prev, h3_extra.1, h3_extra.2.1, h3_extra.2.2⟩

-- ============================================================================
-- Theorem 2: Proofs.md §1 Exact Scale Transport & Quotient Law
-- ============================================================================

def shortcutStep (x : Nat) : Nat :=
  if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

def shortcutIter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => shortcutIter k (shortcutStep x)

def shortcutOddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 then 1 else 0) + shortcutOddCount k (shortcutStep x)

private theorem shortcutStep_lt_iff (x a : Nat) :
    shortcutStep x < (if x % 2 = 1 then 3 * a else a) ↔ x < 2 * a := by
  dsimp [shortcutStep]
  cases hxmod : x % 2 with
  | zero =>
    have hf : ¬ ((0 : Nat) = 1) := by decide
    simp only [hf, ↓reduceIte]
    have hx : x = 2 * (x / 2) := by
      have hd := Nat.div_add_mod x 2
      rw [hxmod, Nat.add_zero] at hd
      exact hd.symm
    have hdiv : x / 2 = x / 2 := rfl
    rw [hx]
    have hcancel : 2 * (x / 2) / 2 = x / 2 := by
      rw [Nat.mul_comm 2 (x / 2)]
      exact Nat.mul_div_cancel (x / 2) (by decide)
    rw [hcancel]
    exact ⟨fun h => Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2),
      fun h => by
        cases Nat.lt_or_ge (x / 2) a with
        | inl hlt => exact hlt
        | inr hge =>
          exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 hge) h)⟩
  | succ r =>
    have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide)
    rw [hxmod] at hlt2
    have hr0 : r = 0 := by
      cases r with
      | zero => rfl
      | succ r' =>
        have : 2 ≤ r' + 2 := Nat.le_add_left 2 r'
        exact False.elim (Nat.not_lt_of_ge this hlt2)
    subst hr0
    simp only [↓reduceIte]
    have hx : x = 2 * (x / 2) + 1 := by
      have hd := Nat.div_add_mod x 2
      rw [hxmod] at hd
      exact hd.symm
    let q := x / 2
    have hxq : x = 2 * q + 1 := hx
    have h3 : (3 * x + 1) / 2 = 3 * q + 2 := by
      have hnum : 3 * x + 1 = (3 * q + 2) * 2 := by
        rw [hxq]
        calc 3 * (2 * q + 1) + 1 = (3 * (2 * q) + 3) + 1 := by rw [Nat.mul_add, Nat.mul_one]
          _ = 6 * q + 4 := by
            have : 3 * (2 * q) = 6 * q := by rw [← Nat.mul_assoc]
            rw [this, Nat.add_assoc]
          _ = (3 * q) * 2 + 2 * 2 := by
            have : 6 * q = (3 * q) * 2 := by
              rw [Nat.mul_comm (3 * q) 2, ← Nat.mul_assoc]
            rw [this]
          _ = (3 * q + 2) * 2 := (Nat.add_mul (3 * q) 2 2).symm
      rw [hnum]
      exact Nat.mul_div_cancel (3 * q + 2) (by decide)
    rw [h3, hxq]
    constructor
    · intro h
      have hle_a : q + 1 ≤ a := by
        cases Nat.lt_or_ge a (q + 1) with
        | inr hok => exact hok
        | inl hlt_a =>
          have h3a : 3 * a + 2 < 3 * (q + 1) := by
            have hle' : a + 1 ≤ q + 1 := hlt_a
            have hm := Nat.mul_le_mul_left 3 hle'
            rw [Nat.mul_add, Nat.mul_one] at hm
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm
          have h3q : 3 * (q + 1) = 3 * q + 3 := by rw [Nat.mul_add, Nat.mul_one]
          have : 3 * a ≤ 3 * q + 2 := by
            rw [h3q] at h3a
            exact Nat.le_trans (Nat.le_add_right (3 * a) 2) (Nat.le_of_lt_succ h3a)
          exact False.elim (Nat.not_lt_of_ge this h)
      have hm := Nat.mul_le_mul_left 2 hle_a
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * q + 1)) hm
    · intro h
      have hle_a : q + 1 ≤ a := by
        cases Nat.lt_or_ge a (q + 1) with
        | inr hok => exact hok
        | inl hlt_a =>
          have hm := Nat.mul_le_mul_left 2 hlt_a
          have h2a : 2 * a + 2 ≤ 2 * q + 2 := by
            rw [Nat.mul_succ] at hm
            exact hm
          have hlt2 : 2 * a ≤ 2 * q + 1 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_succ (2 * a))) h2a)
          exact False.elim (Nat.not_lt_of_ge hlt2 h)
      have hm := Nat.mul_le_mul_left 3 hle_a
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (3 * q + 2)) hm

private theorem div_eq_of_lt_mul_iff {y m x d : Nat} (hm : 0 < m) (hd : 0 < d)
    (hiff : ∀ a : Nat, y < m * a ↔ x < d * a) : y / m = x / d := by
  have hlt_mul_div_succ : ∀ u k : Nat, 0 < k → u < k * (u / k + 1) := by
    intro u k hk
    have hdm := Nat.div_add_mod u k
    have hml := Nat.mod_lt u hk
    calc u = k * (u / k) + u % k := hdm.symm
      _ < k * (u / k) + k := Nat.add_lt_add_left hml _
      _ = k * (u / k + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hmul_div_le : ∀ u k : Nat, k * (u / k) ≤ u := by
    intro u k
    have hdm := Nat.div_add_mod u k
    calc k * (u / k) ≤ k * (u / k) + u % k := Nat.le_add_right _ _
      _ = u := hdm
  have hq1_le : y / m ≤ x / d := by
    cases Nat.lt_or_ge (x / d) (y / m) with
    | inr h => exact h
    | inl hgt =>
      have hx_lt : x < d * (x / d + 1) := hlt_mul_div_succ x d hd
      have hy_lt : y < m * (x / d + 1) := (hiff (x / d + 1)).mpr hx_lt
      have hy_ge : m * (x / d + 1) ≤ y := Nat.le_trans (Nat.mul_le_mul_left m hgt) (hmul_div_le y m)
      exact False.elim (Nat.not_lt_of_ge hy_ge hy_lt)
  have hq2_le : x / d ≤ y / m := by
    cases Nat.lt_or_ge (y / m) (x / d) with
    | inr h => exact h
    | inl hgt =>
      have hy_lt : y < m * (y / m + 1) := hlt_mul_div_succ y m hm
      have hx_lt : x < d * (y / m + 1) := (hiff (y / m + 1)).mp hy_lt
      have hx_ge : d * (y / m + 1) ≤ x := Nat.le_trans (Nat.mul_le_mul_left d hgt) (hmul_div_le x d)
      exact False.elim (Nat.not_lt_of_ge hx_ge hx_lt)
  exact Nat.le_antisymm hq1_le hq2_le

theorem proofs_scale_transport_and_quotient_law :
    (∀ k x a : Nat, shortcutIter k x < 3 ^ shortcutOddCount k x * a ↔ x < 2 ^ k * a) ∧
    (∀ k x : Nat, shortcutIter k x / 3 ^ shortcutOddCount k x = x / 2 ^ k) := by
  have htransport : ∀ k x a : Nat, shortcutIter k x < 3 ^ shortcutOddCount k x * a ↔ x < 2 ^ k * a := by
    intro k
    induction k with
    | zero =>
      intro x a
      simp [shortcutIter, shortcutOddCount]
    | succ k ih =>
      intro x a
      dsimp [shortcutIter, shortcutOddCount]
      cases hxmod : x % 2 with
      | zero =>
        have h : ¬ ((0 : Nat) = 1) := by decide
        simp only [h, ↓reduceIte, Nat.zero_add]
        rw [ih (shortcutStep x) a]
        have h2eq : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by
          rw [Nat.pow_succ]
          ac_rfl
        rw [h2eq]
        have hstep := shortcutStep_lt_iff x (2 ^ k * a)
        rw [hxmod] at hstep
        simp only [h, ↓reduceIte] at hstep
        exact hstep
      | succ r =>
        have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide)
        rw [hxmod] at hlt2
        have hr0 : r = 0 := by
          cases r with
          | zero => rfl
          | succ r' =>
            exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 r') hlt2)
        subst hr0
        simp only [↓reduceIte]
        have h3eq : 3 ^ (1 + shortcutOddCount k (shortcutStep x)) * a =
            3 ^ shortcutOddCount k (shortcutStep x) * (3 * a) := by
          rw [Nat.add_comm, Nat.pow_add, Nat.pow_one]
          ac_rfl
        rw [h3eq, ih (shortcutStep x) (3 * a)]
        have h2eq : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by
          rw [Nat.pow_succ]
          ac_rfl
        rw [h2eq]
        have hstep := shortcutStep_lt_iff x (2 ^ k * a)
        rw [hxmod] at hstep
        simp only [↓reduceIte] at hstep
        have hcomm : 3 * (2 ^ k * a) = 2 ^ k * (3 * a) := by ac_rfl
        rw [hcomm] at hstep
        exact hstep
  refine ⟨htransport, ?_⟩
  intro k x
  exact div_eq_of_lt_mul_iff (pow3_pos _) (pow2_pos _) (htransport k x)

-- ============================================================================
-- Theorem 3: Proofs.md §2 Eq (1) & Eq (2) Counting Skeleton
-- ============================================================================

-- Step representation: (p_i, b_i) for index i from 0 to W-1.
-- Compute C_W, U_W, H inductively as we append the next term (right-fold / snoc or head = W-1).
def prefixCarryC : List (Nat × Nat) → Nat
  | [] => 0
  | (p, _) :: rest => p + 3 * prefixCarryC rest

def prefixCarryU : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: rest => 2 ^ b + 3 * prefixCarryU rest

def prefixMissH : List (Nat × Nat) → Nat
  | [] => 0
  | (p, b) :: rest => (if p < 2 ^ b then 1 else 0) + prefixMissH rest

-- Valid prefix: head is step i = rest.length.
def ValidPrefix : List (Nat × Nat) → Prop
  | [] => True
  | (p, b) :: rest =>
      ValidPrefix rest ∧
      p ≤ 2 ^ b ∧
      3 ^ rest.length < 2 ^ (b + 1) ∧
      (p < 2 ^ b → 2 * p ≤ 2 ^ b)

theorem proofs_eq1_deficit_carry_bound (steps : List (Nat × Nat))
    (hv : ValidPrefix steps) :
    12 * prefixCarryC steps + prefixMissH steps * 3 ^ steps.length ≤
      12 * prefixCarryU steps := by
  induction steps with
  | nil => simp [prefixCarryC, prefixCarryU, prefixMissH]
  | cons hd rest ih =>
    rcases hd with ⟨p, b⟩
    rcases hv with ⟨hv_rest, hp_le, h3_lt, hhalf⟩
    have ih_r := ih hv_rest
    have hpow3_succ : 3 ^ (rest.length + 1) = 3 * 3 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    dsimp [prefixCarryC, prefixCarryU, prefixMissH, List.length]
    rw [hpow3_succ]
    by_cases hdef : p < 2 ^ b
    · simp only [hdef, ↓reduceIte]
      have h2p : 2 * p ≤ 2 ^ b := hhalf hdef
      have h3_lt' : 3 ^ rest.length < 2 * 2 ^ b := by
        have h2b1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2b1] at h3_lt
        exact h3_lt
      -- 12 * p + 3 * 3^i <= 6 * 2^b + 6 * 2^b = 12 * 2^b
      have hterm : 12 * p + 3 * 3 ^ rest.length ≤ 12 * 2 ^ b := by
        have hA : 12 * p ≤ 6 * 2 ^ b := by
          have := Nat.mul_le_mul_left 6 h2p
          calc 12 * p = 6 * (2 * p) := by ac_rfl
          _ ≤ 6 * 2 ^ b := this
        have hB : 3 * 3 ^ rest.length ≤ 6 * 2 ^ b := by
          have hmul := Nat.mul_le_mul_left 3 (Nat.le_of_lt h3_lt')
          calc 3 * 3 ^ rest.length ≤ 3 * (2 * 2 ^ b) := hmul
            _ = (3 * 2) * 2 ^ b := by rw [← Nat.mul_assoc]
            _ = 6 * 2 ^ b := rfl
        omega
      have hdist : (1 + prefixMissH rest) * (3 * 3 ^ rest.length) =
          3 * 3 ^ rest.length + 3 * (prefixMissH rest * 3 ^ rest.length) := by
        rw [Nat.add_mul, Nat.one_mul]
        ac_rfl
      rw [hdist]
      omega
    · simp only [hdef, ↓reduceIte, Nat.zero_add]
      have hdist : prefixMissH rest * (3 * 3 ^ rest.length) =
          3 * (prefixMissH rest * 3 ^ rest.length) := by ac_rfl
      rw [hdist]
      omega

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def countEq (target : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = target then 1 else 0) + countEq target xs

def chargeGap (r : Nat) (cs : List Nat) : Nat :=
  sumList (cs.map (fun d => if d < r then r - d else 0))

private theorem r_mul_len_le_sum_plus_chargeGap (r : Nat) (cs : List Nat) :
    r * cs.length ≤ sumList cs + chargeGap r cs := by
  induction cs with
  | nil => simp [sumList, chargeGap]
  | cons d ds ih =>
    change r * (ds.length + 1) ≤ (d + sumList ds) +
      ((if d < r then r - d else 0) + chargeGap r ds)
    rw [Nat.mul_add, Nat.mul_one]
    by_cases h : d < r
    · simp only [h, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]
      omega

def weightedShortfall (r : Nat) (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => weightedShortfall r B k + (if k < r then (r - k) * B k else 0)

private theorem chargeGap_eq_sum_countEq (r : Nat) (cs : List Nat) :
    chargeGap r cs = weightedShortfall r (fun d => countEq d cs) r := by
  have haux : ∀ k : Nat,
      sumList (cs.map (fun d => if d < k then r - d else 0)) =
        weightedShortfall r (fun d => countEq d cs) k := by
    intro k
    induction k with
    | zero =>
      simp [weightedShortfall]
      induction cs with
      | nil => rfl
      | cons d ds ih => simp [sumList, ih]
    | succ k ih =>
      dsimp [weightedShortfall]
      have hsplit :
          ∀ xs : List Nat,
            sumList (xs.map (fun d => if d < k + 1 then r - d else 0)) =
              sumList (xs.map (fun d => if d < k then r - d else 0)) +
              (if k < r then (r - k) * countEq k xs else 0) := by
        intro xs
        induction xs with
        | nil =>
          simp [sumList, countEq]
        | cons d ds ihx =>
          dsimp [List.map, sumList, countEq]
          rw [ihx]
          by_cases hlt : d < k
          · have hlt1 : d < k + 1 := by omega
            have hneq : ¬ (d = k) := by omega
            simp only [hlt, hlt1, hneq, ↓reduceIte, Nat.zero_add]
            omega
          · by_cases heq : d = k
            · subst heq
              have hlt1 : d < d + 1 := by omega
              simp only [hlt, hlt1, ↓reduceIte, Nat.zero_add]
              by_cases hkr : d < r
              · simp only [hkr, ↓reduceIte]
                rw [Nat.mul_add, Nat.mul_one]
                omega
              · simp only [hkr, ↓reduceIte]
                omega
            · have hnlt1 : ¬ (d < k + 1) := by omega
              simp only [hlt, hnlt1, heq, ↓reduceIte, Nat.zero_add]
      rw [hsplit cs, ih]
  exact haux r

private theorem weightedShortfall_mono (r : Nat) (B1 B2 : Nat → Nat)
    (hle : ∀ d, d < r → B1 d ≤ B2 d) :
    ∀ k : Nat, k ≤ r → weightedShortfall r B1 k ≤ weightedShortfall r B2 k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    have ih := weightedShortfall_mono r B1 B2 hle k (by omega)
    dsimp [weightedShortfall]
    have hkr : k < r := by omega
    simp only [hkr, ↓reduceIte]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left (r - k) (hle k hkr))

theorem deficit_carry_and_window_counting_skeleton_law :
    (∀ steps : List (Nat × Nat), ValidPrefix steps →
      12 * prefixCarryC steps + prefixMissH steps * 3 ^ steps.length ≤
        12 * prefixCarryU steps) ∧
    (∀ (W L r H : Nat) (cs : List Nat) (B : Nat → Nat),
      L ≤ W →
      W - L ≤ cs.length + 2 * H →
      sumList cs ≤ (L - 1) * H →
      (∀ d, d < r → countEq d cs ≤ B d) →
      r * (W - L) ≤ (L - 1 + 2 * r) * H + weightedShortfall r B r) := by
  refine ⟨proofs_eq1_deficit_carry_bound, ?_⟩
  intro W L r H cs B _hLW hwin hsum hB
  have h1 : r * (W - L) ≤ r * (cs.length + 2 * H) := Nat.mul_le_mul_left r hwin
  have h2 : r * cs.length ≤ sumList cs + chargeGap r cs := r_mul_len_le_sum_plus_chargeGap r cs
  have h3 : chargeGap r cs ≤ weightedShortfall r B r := by
    rw [chargeGap_eq_sum_countEq r cs]
    exact weightedShortfall_mono r (fun d => countEq d cs) B hB r (Nat.le_refl r)
  have h4 : r * (cs.length + 2 * H) = r * cs.length + 2 * r * H := by
    rw [Nat.mul_add]
    ac_rfl
  have h5 : (L - 1 + 2 * r) * H = (L - 1) * H + 2 * r * H := Nat.add_mul (L - 1) (2 * r) H
  omega

#print axioms ancestry_minimal_counterexample_first_v2_eq_two_law
#print axioms proofs_scale_transport_and_quotient_law
#print axioms deficit_carry_and_window_counting_skeleton_law

end ProofsDpAncestryGateAndSpacingLaw