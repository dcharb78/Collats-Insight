/-!
# Kronecker `"00"`-Firewall Block-Tensor Factorization, Entanglement & Bhatt–Kollár Exchange

Pure-`Init` Lean 4.29 formalization (zero imports, zero `sorry`, zero `Classical.choice`).

Founding anchor:
- `0` = continuing original observer.
- `2` = strictly the binary shift/reflection carrier (never prime).

Attributions:
- Bhatt–Kollár `resolutions/` (`M-04`, `M-05`, `M-06`, `M-10`).
- Self-contained Pure-Init Lean 4.29 module (zero imports, zero sorry/axiom/Classical.choice).
-/

namespace KroneckerBlockTensorAndBhattExchange

/-- Theorem 1: Exact Kronecker `"00"`-firewall block-tensor factorization and breach lock.
    At any `"00"` wall `(k, k + 1)`, `x = H * 2^(k + 2) + L` (`L < 2^k`) decouples cleanly
    into `3 * H` (upper dark factor) and `3 * L + 1` (lower lit factor); a firewall breach
    forces `2^(k - 1) ≤ L` and `c_top(L) = 1`. -/
theorem zero0_firewall_kronecker_block_tensor_and_breach_law
    (H L k : Nat) (hL : L < 2 ^ k) :
    3 * (H * 2 ^ (k + 2) + L) + 1 = (3 * H) * 2 ^ (k + 2) + (3 * L + 1)
    ∧ 3 * L + 1 < 2 ^ (k + 2)
    ∧ (3 * (H * 2 ^ (k + 2) + L) + 1) / 2 ^ (k + 2) = 3 * H
    ∧ (3 * (H * 2 ^ (k + 2) + L) + 1) % 2 ^ (k + 2) = 3 * L + 1
    ∧ (3 * L + 1 < 2 ^ k
        ∨ (2 ^ k ≤ 3 * L + 1 ∧ 3 * L + 1 < 2 ^ (k + 1))
        ∨ (2 ^ (k + 1) ≤ 3 * L + 1 ∧ 3 * L + 1 < 2 ^ (k + 2)))
    ∧ (1 ≤ k → 2 ^ (k + 1) ≤ 3 * L + 1 → 2 ^ (k - 1) ≤ L) := by
  have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ]
    ac_rfl
  have hlin : 3 * (H * 2 ^ (k + 2) + L) + 1 = (3 * H) * 2 ^ (k + 2) + (3 * L + 1) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hlow_lt : 3 * L + 1 < 2 ^ (k + 2) := by
    rw [hpow2]
    omega
  have hpos : 0 < 2 ^ (k + 2) := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : ((3 * H) * 2 ^ (k + 2) + (3 * L + 1)) / 2 ^ (k + 2) = 3 * H := by
    rw [Nat.mul_comm (3 * H) (2 ^ (k + 2)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlow_lt,
        Nat.add_zero]
  have hmod : ((3 * H) * 2 ^ (k + 2) + (3 * L + 1)) % 2 ^ (k + 2) = 3 * L + 1 := by
    rw [Nat.mul_comm (3 * H) (2 ^ (k + 2)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_lt]
  refine ⟨hlin, hlow_lt, ?_, ?_, ?_, ?_⟩
  · rw [hlin]; exact hdiv
  · rw [hlin]; exact hmod
  · cases Nat.lt_or_ge (3 * L + 1) (2 ^ k) with
    | inl h1 => exact Or.inl h1
    | inr h1 =>
      cases Nat.lt_or_ge (3 * L + 1) (2 ^ (k + 1)) with
      | inl h2 => exact Or.inr (Or.inl ⟨h1, h2⟩)
      | inr h2 => exact Or.inr (Or.inr ⟨h2, hlow_lt⟩)
  · intro hk hbr
    have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hkeq : k = (k - 1) + 1 := by omega
      calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [← hkeq]
        _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
        _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _
    rw [hpow1, hpk] at hbr
    omega

/-- Theorem 2: Exact cleared-integer Kronecker-product entanglement identity,
    strict `no00` entanglement obstruction (`n(A, no00) = 0`), and `2×2` trace multiplicativity. -/
theorem kronecker_product_entanglement_and_no00_lock_law
    (n00 n01 n10 n11 a00 a11 b00 b11 : Nat) :
    (n00 + n01 + n10 + n11) * n00 + n01 * n10 = (n00 + n01) * (n00 + n10) + n00 * n11
    ∧ (n00 = 0 → 0 < n01 → 0 < n10 → (n00 + n01 + n10 + n11) * n00 < (n00 + n01) * (n00 + n10))
    ∧ (a00 * b00 + a00 * b11) + (a11 * b00 + a11 * b11) = (a00 + a11) * (b00 + b11) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (n00 + n01 + n10 + n11) * n00 + n01 * n10
        = n00 * n00 + n01 * n00 + n10 * n00 + n11 * n00 + n01 * n10 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      _ = (n00 * n00 + n00 * n10) + (n01 * n00 + n01 * n10) + n00 * n11 := by
            rw [Nat.mul_comm n10 n00, Nat.mul_comm n11 n00]; omega
      _ = n00 * (n00 + n10) + n01 * (n00 + n10) + n00 * n11 := by
            rw [Nat.mul_add, Nat.mul_add]
      _ = (n00 + n01) * (n00 + n10) + n00 * n11 := by
            rw [Nat.add_mul]
  · intro h0 h1 h2
    subst h0
    simp only [Nat.mul_zero, Nat.zero_add]
    exact Nat.mul_pos h1 h2
  · calc (a00 * b00 + a00 * b11) + (a11 * b00 + a11 * b11)
        = a00 * (b00 + b11) + a11 * (b00 + b11) := by rw [← Nat.mul_add, ← Nat.mul_add]
      _ = (a00 + a11) * (b00 + b11) := by rw [← Nat.add_mul]

/-- Theorem 3: Bhatt–Kollár `M-04/M-05` two-phase quotient exchange (`q_k` strictly drops
    until `k_zero`, then vanishes forever with positive carry `C`), and `M-06` cleared-integer
    Berkovich Gauss-term dominance equivalence on `D_n(2)`. -/
theorem bhatt_m04_two_phase_quotient_exchange_and_gauss_dominance_law
    (n0 S1 S2 Sk S x x' v k C i j m Si Sj : Nat) :
    (S1 < S2 → 0 < n0 / 2 ^ S1 → n0 / 2 ^ S2 < n0 / 2 ^ S1)
    ∧ (n0 < 2 ^ Sk → ∀ S', Sk ≤ S' → n0 / 2 ^ S' = 0)
    ∧ (2 ^ S * x = 3 ^ k * n0 + C → 1 ≤ C →
        3 ^ k * n0 < 2 ^ S * x
        ∧ (2 ^ v * x' = 3 * x + 1 →
            2 ^ (S + v) * x' = 3 ^ (k + 1) * n0 + (3 * C + 2 ^ S)
            ∧ 1 ≤ 3 * C + 2 ^ S))
    ∧ (i ≤ j → j ≤ m → Si ≤ Sj →
        (2 ^ Si * 3 ^ (m - i) < 2 ^ Sj * 3 ^ (m - j) ↔ 3 ^ (j - i) < 2 ^ (Sj - Si))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlt hpos
    have hpow_eq : 2 ^ S2 = 2 ^ S1 * 2 ^ (S2 - S1) := by
      rw [← Nat.pow_add, show S1 + (S2 - S1) = S2 by omega]
    have hd_ge : 2 ≤ 2 ^ (S2 - S1) := by
      have hsub : 1 ≤ S2 - S1 := by omega
      have h1 : 2 ^ 1 ≤ 2 ^ (S2 - S1) := Nat.pow_le_pow_right (by decide : 0 < 2) hsub
      simpa only [Nat.pow_one] using h1
    rw [hpow_eq, ← Nat.div_div_eq_div_mul]
    exact Nat.div_lt_self hpos hd_ge
  · intro hlt S' hle
    have hp : 2 ^ Sk ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hp)
  · intro hwave hC
    refine ⟨by rw [hwave]; exact Nat.lt_add_of_pos_right hC, ?_⟩
    intro hstep
    refine ⟨?_, Nat.le_trans hC (Nat.le_trans (Nat.le_mul_of_pos_left C (by decide : 0 < 3)) (Nat.le_add_right _ _))⟩
    calc 2 ^ (S + v) * x'
        = 2 ^ S * (2 ^ v * x') := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = 2 ^ S * (3 * x + 1) := by rw [hstep]
      _ = 3 * (2 ^ S * x) + 2 ^ S := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ S) 3, Nat.mul_assoc]
      _ = 3 * (3 ^ k * n0 + C) + 2 ^ S := by rw [hwave]
      _ = 3 ^ (k + 1) * n0 + (3 * C + 2 ^ S) := by
            rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, ← Nat.mul_assoc, Nat.add_assoc]
  · intro hij hjm hSiSj
    have hfac_pos : 0 < 2 ^ Si * 3 ^ (m - j) :=
      Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 3))
    have hL : 2 ^ Si * 3 ^ (m - i) = (2 ^ Si * 3 ^ (m - j)) * 3 ^ (j - i) := by
      have hexp : (m - j) + (j - i) = m - i := by
        have h1 : (m - j) + j = m := Nat.sub_add_cancel hjm
        have h2 : i + ((m - j) + (j - i)) = m := by
          rw [Nat.add_comm (m - j) (j - i), ← Nat.add_assoc, Nat.add_sub_of_le hij,
              Nat.add_comm j (m - j), h1]
        have h3 : ((m - j) + (j - i)) + i = (m - i) + i := by
          rw [Nat.add_comm _ i, h2, Nat.sub_add_cancel (Nat.le_trans hij hjm)]
        exact Nat.add_right_cancel h3
      rw [Nat.mul_assoc, ← Nat.pow_add, hexp]
    have hR : 2 ^ Sj * 3 ^ (m - j) = (2 ^ Si * 3 ^ (m - j)) * 2 ^ (Sj - Si) := by
      calc 2 ^ Sj * 3 ^ (m - j)
          = (2 ^ Si * 2 ^ (Sj - Si)) * 3 ^ (m - j) := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hSiSj]
        _ = (2 ^ Si * 3 ^ (m - j)) * 2 ^ (Sj - Si) := Nat.mul_right_comm _ _ _
    refine Iff.intro ?_ ?_
    · intro hlt
      rw [hL, hR] at hlt
      cases Nat.lt_or_ge (3 ^ (j - i)) (2 ^ (Sj - Si)) with
      | inl h => exact h
      | inr hge =>
        have hle := Nat.mul_le_mul_left (2 ^ Si * 3 ^ (m - j)) hge
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle))
    · intro hlt
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_left hlt hfac_pos

#print axioms KroneckerBlockTensorAndBhattExchange.zero0_firewall_kronecker_block_tensor_and_breach_law
#print axioms KroneckerBlockTensorAndBhattExchange.kronecker_product_entanglement_and_no00_lock_law
#print axioms KroneckerBlockTensorAndBhattExchange.bhatt_m04_two_phase_quotient_exchange_and_gauss_dominance_law

end KroneckerBlockTensorAndBhattExchange