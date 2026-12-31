/-
  DoubleHelixRungDiagonalAndZipperLaw.lean
  Pure `Init` Lean 4.29.0-rc6 formalization (0 Mathlib, 0 `sorry`, 0 `native_decide`,
  0 custom axioms, strictly ⊆ [propext, Quot.sound]).

  Round #28 (The Single Rung & Double-Helix Zipper):
  Formalizes three exact theorems from Carry/Diagonal.md and Carry/Width.md:
    1. `diagonal_two_bit_rung_and_trit_decode_law`:
       - All 4 length-2 parity suffixes (00, 01, 10, 11) have C ∈ {0, 2, 1, 5} < 3^a,
         so (4 * X) / 3^r = h = y / 3^(r - a) (exact 2-bit rung identity!).
       - For any Q0 = 3 * Q1 + d with d < 3, the mod-4 rung pairs q0 = Q0 % 4, q1 = Q1 % 4
         recover d exactly: (q0 + 4 - (3 * q1) % 4) % 4 = d.
    2. `diagonal_three_bit_carry_and_alternating_pair_law`:
       - All 8 length-3 parity suffixes (000..111) have C ∈ {0, 4, 2, 10, 1, 7, 5, 19}:
         the 6 non-{001, 011} suffixes have C < 3^a (zero carry);
         001 (a = 1, C = 4) and 011 (a = 2, C = 10) satisfy
         (8 * X) / 3^r = h + (if e + 1 = 3^(r - a) then 1 else 0),
         and e + 1 = 3^(r - a) ↔ 3^r ∣ 8 * X - 1!
       - Whenever 8 * X = m * 3^r + 1 (1 ≤ m), m % 8 = (if r % 2 = 1 then 5 else 7)
         and ((4 * X) / 3^r) % 4 = (if r % 2 = 1 then 2 else 3) (10, 11, 10, 11...).
    3. `carry_width_nonfresh_step_and_zipper_bound_law`:
       - Non-fresh single step: 2^v * X' = 3 * X + 1 (v ≥ 1) and 4 * X < 3^(W + 1)
         imply 4 * X' < 3^(W + 2) (zero backward jump!).
       - Single-step non-fresh growth: 2 * (X' + 1) ≤ 3 * (X + 1).
       - Zipper telescoping: W 0 = 0 and ∀ j, W (j + 1) ≤ W j + 1 + J j imply
         W N ≤ N + sumPrefix J N.
  Note: `2` is strictly the binary shift/reflection carrier (never prime).
-/

namespace DoubleHelixRungDiagonalAndZipperLaw

private theorem pow3_pos (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide)

private theorem div_pow3_exact (h e C a b r : Nat) (hr : a + b = r) (he : e < 3 ^ b)
    (hC : C < 3 ^ a) : (3 ^ a * (3 ^ b * h + e) + C) / 3 ^ r = h := by
  have hpow : 3 ^ a * 3 ^ b = 3 ^ r := by rw [← Nat.pow_add, hr]
  have h3a_pos : 0 < 3 ^ a := pow3_pos a
  have h3r_pos : 0 < 3 ^ r := pow3_pos r
  have hrem_lt : 3 ^ a * e + C < 3 ^ r := by
    have he1 : e + 1 ≤ 3 ^ b := he
    have hm := Nat.mul_le_mul_left (3 ^ a) he1
    rw [Nat.mul_add, Nat.mul_one, hpow] at hm
    omega
  have hnum : 3 ^ a * (3 ^ b * h + e) + C = 3 ^ r * h + (3 ^ a * e + C) := by
    rw [Nat.mul_add]
    have ht : 3 ^ a * (3 ^ b * h) = 3 ^ r * h := by
      calc 3 ^ a * (3 ^ b * h) = (3 ^ a * 3 ^ b) * h := by ac_rfl
        _ = 3 ^ r * h := by rw [hpow]
    rw [ht]
    omega
  rw [hnum, Nat.mul_add_div h3r_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

-- ============================================================================
-- Theorem 1: Carry/Diagonal.md 2-Bit Rung Identity & Trit Decoding
-- ============================================================================

theorem diagonal_two_bit_rung_and_trit_decode_law :
    (∀ (h e b r X y : Nat),
      ((0 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 4 * X = 3 ^ 0 * y + 0) ∨
       (1 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 4 * X = 3 ^ 1 * y + 2) ∨
       (1 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 4 * X = 3 ^ 1 * y + 1) ∨
       (2 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 4 * X = 3 ^ 2 * y + 5)) →
      (4 * X) / 3 ^ r = h) ∧
    (∀ (Q0 Q1 d : Nat), d < 3 → Q0 = 3 * Q1 + d →
      (Q0 % 4 + 4 - (3 * (Q1 % 4)) % 4) % 4 = d) := by
  constructor
  · intro h e b r X y hcase
    rcases hcase with ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩
    · rw [hX, hy]; exact div_pow3_exact h e 0 0 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 2 1 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 1 1 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 5 2 b r hr he (by decide)
  · intro Q0 Q1 d hd hQ
    omega

-- ============================================================================
-- Theorem 2: Carry/Diagonal.md 3-Bit Carry Law & 10/11 Alternation
-- ============================================================================

private theorem three_pow_mod8 (r : Nat) :
    3 ^ r % 8 = if r % 2 = 1 then 3 else 1 := by
  induction r with
  | zero => decide
  | succ k ih =>
    have hstep : 3 ^ (k + 1) % 8 = (3 ^ k * 3) % 8 := by rw [Nat.pow_succ]
    rw [hstep, Nat.mul_mod, ih]
    by_cases hk : k % 2 = 1
    · have hk1 : ¬ ((k + 1) % 2 = 1) := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]

private theorem div_pow3_carry_exact (h e C a b r X : Nat)
    (hapos : 1 ≤ a) (hrpos : 1 ≤ r) (hr : a + b = r) (he : e < 3 ^ b) (hC : C = 3 ^ a + 1)
    (hX : 8 * X = 3 ^ a * (3 ^ b * h + e) + C) :
    (8 * X) / 3 ^ r = h + (if e + 1 = 3 ^ b then 1 else 0) ∧
    (e + 1 = 3 ^ b ↔ 3 ^ r ∣ 8 * X - 1) := by
  have hpow : 3 ^ a * 3 ^ b = 3 ^ r := by rw [← Nat.pow_add, hr]
  have h3a_pos : 0 < 3 ^ a := pow3_pos a
  have h3r_pos : 0 < 3 ^ r := pow3_pos r
  have hnum : 8 * X = 3 ^ r * h + 3 ^ a * (e + 1) + 1 := by
    rw [hX, hC, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have ht : 3 ^ a * (3 ^ b * h) = 3 ^ r * h := by
      calc 3 ^ a * (3 ^ b * h) = (3 ^ a * 3 ^ b) * h := by ac_rfl
        _ = 3 ^ r * h := by rw [hpow]
    rw [ht]
    omega
  constructor
  · by_cases htop : e + 1 = 3 ^ b
    · simp only [htop, ↓reduceIte]
      have hnum2 : 8 * X = 3 ^ r * (h + 1) + 1 := by
        rw [hnum, htop, hpow, Nat.mul_add, Nat.mul_one]
      have h1lt : 1 < 3 ^ r := by
        have hge3 : 3 ≤ 3 ^ r := by
          have := Nat.pow_le_pow_right (by decide : 0 < 3) hrpos
          simpa using this
        omega
      rw [hnum2, Nat.mul_add_div h3r_pos, Nat.div_eq_of_lt h1lt, Nat.add_zero]
    · simp only [htop, ↓reduceIte, Nat.add_zero]
      have he_le : e + 2 ≤ 3 ^ b := by omega
      have hrem_lt : 3 ^ a * (e + 1) + 1 < 3 ^ r := by
        have hm := Nat.mul_le_mul_left (3 ^ a) he_le
        rw [show e + 2 = (e + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, hpow] at hm
        have h1_lt_3a : 1 < 3 ^ a := by
          have hge3 : 3 ≤ 3 ^ a := by
            have := Nat.pow_le_pow_right (by decide : 0 < 3) hapos
            simp at this
            exact this
          omega
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1_lt_3a _) hm
      have hnum2 : 8 * X = 3 ^ r * h + (3 ^ a * (e + 1) + 1) := by rw [hnum]; omega
      rw [hnum2, Nat.mul_add_div h3r_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  · constructor
    · intro htop
      refine ⟨h + 1, ?_⟩
      rw [hnum, htop, hpow, Nat.mul_add, Nat.mul_one]
      omega
    · intro hdvd
      rcases hdvd with ⟨k, hk⟩
      have hsub : 3 ^ r * h + 3 ^ a * (e + 1) = 3 ^ r * k := by omega
      have he_eq_k : 3 ^ a * (e + 1) = 3 ^ r * (k - h) := by
        have hle : h ≤ k := by
          cases Nat.lt_or_ge k h with
          | inr hok => exact hok
          | inl hlt =>
            have hm := Nat.mul_le_mul_left (3 ^ r) hlt
            rw [Nat.mul_succ] at hm
            omega
        rw [Nat.mul_sub]
        omega
      rw [← hpow, Nat.mul_assoc] at he_eq_k
      have hdiv_eq : e + 1 = 3 ^ b * (k - h) := Nat.eq_of_mul_eq_mul_left h3a_pos he_eq_k
      have hkh1 : k - h = 1 := by
        cases hkh : k - h with
        | zero => rw [hkh, Nat.mul_zero] at hdiv_eq; omega
        | succ d =>
          cases d with
          | zero => rfl
          | succ d' =>
            rw [hkh] at hdiv_eq
            have h2b : 2 * 3 ^ b ≤ (d' + 2) * 3 ^ b := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.mul_comm (3 ^ b) (d' + 2)] at hdiv_eq
            omega
      rw [hkh1, Nat.mul_one] at hdiv_eq
      exact hdiv_eq

theorem diagonal_three_bit_carry_and_alternating_pair_law :
    (∀ (h e b r X y : Nat),
      ((0 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 0 * y + 0) ∨
       (1 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 1 * y + 2) ∨
       (1 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 1 * y + 1) ∨
       (2 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 2 * y + 7) ∨
       (2 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 2 * y + 5) ∨
       (3 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 3 * y + 19)) →
      (8 * X) / 3 ^ r = h) ∧
    (∀ (h e b r X y : Nat), 1 ≤ r →
      ((1 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 1 * y + 4) ∨
       (2 + b = r ∧ e < 3 ^ b ∧ y = 3 ^ b * h + e ∧ 8 * X = 3 ^ 2 * y + 10)) →
      (8 * X) / 3 ^ r = h + (if e + 1 = 3 ^ b then 1 else 0) ∧
      (e + 1 = 3 ^ b ↔ 3 ^ r ∣ 8 * X - 1)) ∧
    (∀ (X m r : Nat), 1 ≤ r → 1 ≤ m → 8 * X = m * 3 ^ r + 1 →
      m % 8 = (if r % 2 = 1 then 5 else 7) ∧
      ((4 * X) / 3 ^ r) % 4 = (if r % 2 = 1 then 2 else 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h e b r X y hcase
    rcases hcase with ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩ |
      ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩
    · rw [hX, hy]; exact div_pow3_exact h e 0 0 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 2 1 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 1 1 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 7 2 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 5 2 b r hr he (by decide)
    · rw [hX, hy]; exact div_pow3_exact h e 19 3 b r hr he (by decide)
  · intro h e b r X y hrpos hcase
    rcases hcase with ⟨hr, he, hy, hX⟩ | ⟨hr, he, hy, hX⟩
    · rw [hy] at hX
      exact div_pow3_carry_exact h e 4 1 b r X (by decide) hrpos hr he (by decide) hX
    · rw [hy] at hX
      exact div_pow3_carry_exact h e 10 2 b r X (by decide) hrpos hr he (by decide) hX
  · intro X m r hrpos hm hX
    have h3m8 := three_pow_mod8 r
    have hmod_prod : (m * 3 ^ r) % 8 = 7 := by omega
    rw [Nat.mul_mod, h3m8] at hmod_prod
    have hm8 : m % 8 = (if r % 2 = 1 then 5 else 7) := by
      by_cases hr : r % 2 = 1
      · simp only [hr, ↓reduceIte] at hmod_prod ⊢
        omega
      · simp only [hr, ↓reduceIte] at hmod_prod ⊢
        omega
    have hm_odd : m % 2 = 1 := by
      by_cases hr : r % 2 = 1 <;> simp [hr] at hm8 <;> omega
    have h4X_eq : 4 * X = 3 ^ r * ((m - 1) / 2) + (3 ^ r + 1) / 2 := by
      have hm_eq : m = 2 * ((m - 1) / 2) + 1 := by omega
      have h3r_odd : 3 ^ r % 2 = 1 := by
        have : 3 ^ r % 8 = if r % 2 = 1 then 3 else 1 := h3m8
        by_cases hr : r % 2 = 1 <;> simp [hr] at this <;> omega
      have h3r_eq : 3 ^ r + 1 = 2 * ((3 ^ r + 1) / 2) := by omega
      rw [hm_eq, Nat.add_mul, Nat.one_mul] at hX
      rw [Nat.mul_assoc 2 ((m - 1) / 2) (3 ^ r), Nat.mul_comm ((m - 1) / 2) (3 ^ r)] at hX
      omega
    have hrem_lt : (3 ^ r + 1) / 2 < 3 ^ r := by
      have hge3 : 3 ≤ 3 ^ r := by
        have := Nat.pow_le_pow_right (by decide : 0 < 3) hrpos
        simpa using this
      omega
    have hq_eq : (4 * X) / 3 ^ r = (m - 1) / 2 := by
      rw [h4X_eq, Nat.mul_add_div (pow3_pos r), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    refine ⟨hm8, ?_⟩
    rw [hq_eq]
    by_cases hr : r % 2 = 1
    · simp only [hr, ↓reduceIte] at hm8 ⊢; omega
    · simp only [hr, ↓reduceIte] at hm8 ⊢; omega

-- ============================================================================
-- Theorem 3: Carry/Width.md Non-Fresh Step & Zipper Telescoping Bound
-- ============================================================================

def sumPrefix (J : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumPrefix J k + J k

theorem carry_width_nonfresh_step_and_zipper_bound_law :
    (∀ (X X' v W : Nat), 1 ≤ v → 2 ^ v * X' = 3 * X + 1 → 4 * X < 3 ^ (W + 1) →
      4 * X' < 3 ^ (W + 2)) ∧
    (∀ (X X' v : Nat), 1 ≤ v → 2 ^ v * X' = 3 * X + 1 →
      2 * (X' + 1) ≤ 3 * (X + 1)) ∧
    (∀ (W J : Nat → Nat) (N : Nat),
      W 0 = 0 →
      (∀ j : Nat, W (j + 1) ≤ W j + 1 + J j) →
      W N ≤ N + sumPrefix J N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X X' v W hv heq hlt
    have h2v : 2 ≤ 2 ^ v := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hv
      simpa using this
    have h2X' : 2 * X' ≤ 3 * X + 1 := by
      have hm := Nat.mul_le_mul_right X' h2v
      omega
    have h4X' : 4 * X' ≤ 6 * X + 2 := by omega
    have h4X_le : 4 * X + 1 ≤ 3 ^ (W + 1) := hlt
    have h3W2 : 3 ^ (W + 2) = 3 * 3 ^ (W + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h3W2]
    have h3_ge : 3 * (4 * X + 1) ≤ 3 * 3 ^ (W + 1) := Nat.mul_le_mul_left 3 h4X_le
    omega
  · intro X X' v hv heq
    have h2v : 2 ≤ 2 ^ v := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hv
      simpa using this
    have h2X' : 2 * X' ≤ 3 * X + 1 := by
      have hm := Nat.mul_le_mul_right X' h2v
      omega
    omega
  · intro W J N h0 hstep
    induction N with
    | zero => simp [h0, sumPrefix]
    | succ k ih =>
      dsimp [sumPrefix]
      have hs := hstep k
      omega

#print axioms diagonal_two_bit_rung_and_trit_decode_law
#print axioms diagonal_three_bit_carry_and_alternating_pair_law
#print axioms carry_width_nonfresh_step_and_zipper_bound_law

end DoubleHelixRungDiagonalAndZipperLaw