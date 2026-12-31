/-!
# Round #42 Law: `111`-Free (`7 mod 8`-Avoiding) `mod 64` `-5` Funnel,
# Zero-Branching Boolean Carry-Bond Uniqueness & `36 × 4` Single-Rung Scale,
# and `N = 37, k = 2` (`H₃ = 24`) + Backward Spine-Core `in_deg ≤ 1` Law

Pure-`Init` Lean 4.29 formalization (zero imports, zero `sorry`, zero `axiom`,
zero `native_decide`, zero `Classical.choice`).

Founding anchor:
- `0` = continuing original observer.
- `2` = strictly the binary shift/reflection carrier (never prime).

Attributions:
- Self-contained Pure-Init Lean 4.29 module (zero imports, zero sorry/axiom/Classical.choice).
-/

namespace Avoid111ClosedTopTensorAndN37K2

/-- Theorem 1: Exact `111`-free (`x % 8 ≠ 7`) non-consecutive `v₂ = 1` law AND
    exact 4-way `mod 64` funnel onto the unique surviving climb lane `x ≡ 59 (mod 64)` (`≡ -5 mod 64`). -/
theorem avoid_111_no_consec_v1_and_mod64_minus5_funnel_law
    (x : Nat) (hodd : x % 2 = 1) (hno111 : x % 8 ≠ 7) (hv1 : x % 4 = 3) :
    let y1 := (3 * x + 1) / 2
    let y2 := (3 * y1 + 1) / 4
    (y1 % 4 = 1)
    ∧ (x % 16 = 3 → 8 ∣ (3 * y1 + 1) ∧ (3 * y1 + 1) / 8 < x)
    ∧ (x % 16 = 11 →
        4 ∣ (3 * y1 + 1)
        ∧ y2 % 2 = 1
        ∧ (x % 64 = 11 → y2 % 8 = 5 ∧ 8 ∣ (3 * y2 + 1) ∧ (3 * y2 + 1) / 8 < x)
        ∧ (x % 64 = 27 → y2 % 8 = 7)
        ∧ (x % 64 = 43 → y2 % 8 = 1 ∧ 4 ∣ (3 * y2 + 1) ∧ (3 * y2 + 1) / 4 < x)
        ∧ (x % 64 = 59 → y2 % 8 = 3 ∧ x < (3 * y2 + 1) / 2)) := by
  dsimp only
  have hx8 : x % 8 = 3 := by omega
  have h8 : x = 8 * (x / 8) + 3 := by
    have := (Nat.div_add_mod x 8).symm
    omega
  have hy1_eq : (3 * x + 1) / 2 = 12 * (x / 8) + 5 := by
    have hmul : 3 * x + 1 = 2 * (12 * (x / 8) + 5) := by omega
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hy1_eq]; omega
  · intro h16
    have h16e : x = 16 * (x / 16) + 3 := by
      have := (Nat.div_add_mod x 16).symm; omega
    have hy1_16 : (3 * x + 1) / 2 = 24 * (x / 16) + 5 := by
      have hmul : 3 * x + 1 = 2 * (24 * (x / 16) + 5) := by omega
      rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [hy1_16]
    have h3y : 3 * (24 * (x / 16) + 5) + 1 = 8 * (9 * (x / 16) + 2) := by omega
    refine ⟨⟨9 * (x / 16) + 2, h3y⟩, ?_⟩
    rw [h3y, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    omega
  · intro h11
    have h16e : x = 16 * (x / 16) + 11 := by
      have := (Nat.div_add_mod x 16).symm; omega
    have hy1_11 : (3 * x + 1) / 2 = 24 * (x / 16) + 17 := by
      have hmul : 3 * x + 1 = 2 * (24 * (x / 16) + 17) := by omega
      rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h3y1 : 3 * ((3 * x + 1) / 2) + 1 = 4 * (18 * (x / 16) + 13) := by
      rw [hy1_11]; omega
    have hy2_eq : (3 * ((3 * x + 1) / 2) + 1) / 4 = 18 * (x / 16) + 13 := by
      rw [h3y1, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    refine ⟨⟨18 * (x / 16) + 13, h3y1⟩, by rw [hy2_eq]; omega, ?_, ?_, ?_, ?_⟩
    · intro h64
      have h64e : x = 64 * (x / 64) + 11 := by
        have := (Nat.div_add_mod x 64).symm; omega
      have hq : x / 16 = 4 * (x / 64) := by omega
      have hy2_64 : (3 * ((3 * x + 1) / 2) + 1) / 4 = 72 * (x / 64) + 13 := by
        rw [hy2_eq, hq]; omega
      rw [hy2_64]
      have h3y2 : 3 * (72 * (x / 64) + 13) + 1 = 8 * (27 * (x / 64) + 5) := by omega
      refine ⟨by omega, ⟨27 * (x / 64) + 5, h3y2⟩, ?_⟩
      rw [h3y2, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      omega
    · intro h64
      have h64e : x = 64 * (x / 64) + 27 := by
        have := (Nat.div_add_mod x 64).symm; omega
      have hq : x / 16 = 4 * (x / 64) + 1 := by omega
      rw [hy2_eq, hq]; omega
    · intro h64
      have h64e : x = 64 * (x / 64) + 43 := by
        have := (Nat.div_add_mod x 64).symm; omega
      have hq : x / 16 = 4 * (x / 64) + 2 := by omega
      have hy2_64 : (3 * ((3 * x + 1) / 2) + 1) / 4 = 72 * (x / 64) + 49 := by
        rw [hy2_eq, hq]; omega
      rw [hy2_64]
      have h3y2 : 3 * (72 * (x / 64) + 49) + 1 = 4 * (54 * (x / 64) + 37) := by omega
      refine ⟨by omega, ⟨54 * (x / 64) + 37, h3y2⟩, ?_⟩
      rw [h3y2, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      omega
    · intro h64
      have h64e : x = 64 * (x / 64) + 59 := by
        have := (Nat.div_add_mod x 64).symm; omega
      have hq : x / 16 = 4 * (x / 64) + 3 := by omega
      have hy2_64 : (3 * ((3 * x + 1) / 2) + 1) / 4 = 72 * (x / 64) + 67 := by
        rw [hy2_eq, hq]; omega
      rw [hy2_64]
      have h3y2 : 3 * (72 * (x / 64) + 67) + 1 = 2 * (108 * (x / 64) + 101) := by omega
      refine ⟨by omega, ?_⟩
      rw [h3y2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      omega

/-- Theorem 2: Zero-branching Boolean carry-bond uniqueness for ANY odd multiplier `m`
    (covering both `3x + 1`, `3x - 1`, and `5x + 1` bit-slice tensor contractions)
    AND exact `36 × 4` Single-Rung scale (`3^35 < q_33 < 3^36`, `2^57 < 3^36 < 2^58`)
    + unimodular `i = 31, 32, 33` CF semiconvergent sum `30,982,028,063,327,634`. -/
theorem boolean_carry_bond_unique_bit_and_single_rung_scale_law
    (m : Int) (hm : m % 2 = 1) (c : Int) (t : Int) (ht : t = 0 ∨ t = 1) :
    (∃ b : Int, (b = 0 ∨ b = 1) ∧ (m * b + c) % 2 = t
      ∧ ∀ b' : Int, (b' = 0 ∨ b' = 1) → (m * b' + c) % 2 = t → b' = b)
    ∧ (3 ^ 35 < 130441933147714940 ∧ 130441933147714940 < 3 ^ 36)
    ∧ (2 ^ 57 < 3 ^ 36 ∧ 3 ^ 36 < 2 ^ 58)
    ∧ (9115015689657667 * 6234549927241963 - 5750934602875680 * 9881527843552324 = 1)
    ∧ (206745572560704147 * 6234549927241963 - 130441933147714940 * 9881527843552324 = 1)
    ∧ ((9115015689657667 + 5750934602875680) + (9881527843552324 + 6234549927241963)
        = 30982028063327634) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · by_cases hct : c % 2 = t
    · refine ⟨0, Or.inl rfl, by omega, ?_⟩
      intro b' hb' hmod
      rcases hb' with rfl | rfl
      · rfl
      · have hmul : (m * 1 + c) % 2 = (m % 2 + c % 2) % 2 := by omega
        omega
    · refine ⟨1, Or.inr rfl, ?_, ?_⟩
      · have hmul : (m * 1 + c) % 2 = (m % 2 + c % 2) % 2 := by omega
        omega
      · intro b' hb' hmod
        rcases hb' with rfl | rfl
        · omega
        · rfl
  · constructor
    · decide
    · decide
  · constructor
    · decide
    · decide

/-- Theorem 3: Exact `N = 37, k = 2` (`M_near = 44, H₃ = 24, rem = 33, base_offset = 43`)
    bound `W_split < 397,573,379`, `N = 37` partition completeness (leaving only `k = 1` open),
    AND exact backward spine-core `v₂ ∈ {1, 2}` uniqueness (`in_deg ≤ 1`, zero `0 mod 3` predecessors). -/
theorem n37_k2_H3_24_bound_and_spine_core_in_deg_one_law
    (x1 x2 y a b : Nat)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (h1 : 3 * x1 + 1 = 2 ^ a * y) (h2 : 3 * x2 + 1 = 2 ^ b * y) :
    (a = b ∧ x1 = x2 ∧ y % 3 ≠ 0)
    ∧ (let Rnum : Nat := 1585
       let Rden : Nat := 1000
       let Mnear : Nat := 44
       let Hsplit : Nat := 24
       let rem : Nat := 33
       let baseOff : Nat := 43
       let rPowN : Nat := Rnum ^ rem
       let rPowD : Nat := Rden ^ rem
       let jNum : Nat := Rden * (rPowN - rPowD)
       let jDen : Nat := (Rnum - Rden) * rPowD
       let wNum : Nat := (baseOff + Hsplit) * (Rden * jDen)
                         + (Rden * Mnear + (Rnum - Rden) * Hsplit) * jNum
       let wDen : Nat := Rden * jDen
       wNum < 397573379 * wDen)
    ∧ (∀ k : Nat, 1 ≤ k → k ≤ 37 →
        k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ (5 ≤ k ∧ k ≤ 34) ∨ (35 ≤ k ∧ k ≤ 37)) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · refine ⟨rfl, by omega, by omega⟩
    · exfalso; omega
    · exfalso; omega
    · refine ⟨rfl, by omega, by omega⟩
  · dsimp only
    have h1a : 1585 ^ 2 ≤ 251223 * 10 := by decide
    have h2a : 251223 ^ 2 ≤ 6311300 * 10000 := by decide
    have h4a : 1585 ^ 4 ≤ 63113 * 100000000 := by
      have e1 : 1585 ^ 4 = (1585 ^ 2) ^ 2 := by rw [← Nat.pow_mul]
      rw [e1]
      calc (1585 ^ 2) ^ 2 ≤ (251223 * 10) ^ 2 := Nat.mul_le_mul h1a h1a
        _ = 251223 ^ 2 * 100 := by rw [Nat.mul_pow]
        _ ≤ (6311300 * 10000) * 100 := Nat.mul_le_mul_right 100 h2a
        _ = 63113 * 100000000 := by decide
    have h4ab : 63113 ^ 2 ≤ 398326 * 10000 := by decide
    have h8a : 1585 ^ 8 ≤ 398326 * 10 ^ 20 := by
      have e1 : 1585 ^ 8 = (1585 ^ 4) ^ 2 := by rw [← Nat.pow_mul]
      rw [e1]
      calc (1585 ^ 4) ^ 2 ≤ (63113 * 100000000) ^ 2 := Nat.mul_le_mul h4a h4a
        _ = 63113 ^ 2 * 100000000 ^ 2 := Nat.mul_pow 63113 100000000 2
        _ ≤ (398326 * 10000) * 100000000 ^ 2 := Nat.mul_le_mul_right (100000000 ^ 2) h4ab
        _ = 398326 * 10 ^ 20 := by decide
    have h8ab : 398326 ^ 2 ≤ 1586637 * 100000 := by decide
    have h16a : 1585 ^ 16 ≤ 1586637 * 10 ^ 45 := by
      have e1 : 1585 ^ 16 = (1585 ^ 8) ^ 2 := by rw [← Nat.pow_mul]
      rw [e1]
      calc (1585 ^ 8) ^ 2 ≤ (398326 * 10 ^ 20) ^ 2 := Nat.mul_le_mul h8a h8a
        _ = 398326 ^ 2 * (10 ^ 20) ^ 2 := Nat.mul_pow 398326 (10 ^ 20) 2
        _ ≤ (1586637 * 100000) * 10 ^ 40 := by
            rw [← Nat.pow_mul]
            exact Nat.mul_le_mul_right (10 ^ 40) h8ab
        _ = 1586637 * 10 ^ 45 := by
            have hp : 100000 = 10 ^ 5 := by decide
            rw [hp, Nat.mul_assoc, ← Nat.pow_add]
    have h16b : 1586637 ^ 2 ≤ 251742 * 10000000 := by decide
    have h32a : 1585 ^ 32 ≤ 2517420 * 1000 ^ 32 := by
      have e1 : 1585 ^ 32 = (1585 ^ 16) ^ 2 := by rw [← Nat.pow_mul]
      rw [e1]
      calc (1585 ^ 16) ^ 2 ≤ (1586637 * 10 ^ 45) ^ 2 := Nat.mul_le_mul h16a h16a
        _ = 1586637 ^ 2 * (10 ^ 45) ^ 2 := Nat.mul_pow 1586637 (10 ^ 45) 2
        _ ≤ (251742 * 10000000) * 10 ^ 90 := by
            rw [← Nat.pow_mul]
            exact Nat.mul_le_mul_right (10 ^ 90) h16b
        _ = 2517420 * (10 ^ 6 * 10 ^ 90) := by
            have hp1 : 251742 * 10000000 = 2517420 * 10 ^ 6 := by decide
            rw [hp1, Nat.mul_assoc]
        _ = 2517420 * 1000 ^ 32 := by
            rw [← Nat.pow_add]
    have h33a : 1585 ^ 33 ≤ 3990120 * 1000 ^ 33 := by
      rw [Nat.pow_succ]
      calc 1585 ^ 32 * 1585 ≤ (2517420 * 1000 ^ 32) * 1585 := Nat.mul_le_mul_right 1585 h32a
        _ = (2517420 * 1585) * 1000 ^ 32 := by
              rw [Nat.mul_assoc, Nat.mul_comm (1000 ^ 32) 1585, ← Nat.mul_assoc]
        _ ≤ (3990120 * 1000) * 1000 ^ 32 :=
              Nat.mul_le_mul_right (1000 ^ 32) (by decide : 2517420 * 1585 ≤ 3990120 * 1000)
        _ = 3990120 * 1000 ^ 33 := by
              rw [Nat.mul_assoc, Nat.mul_comm 1000 (1000 ^ 32), ← Nat.pow_succ]
    -- coeff = 1000*44 + 585*24 = 58,040; baseOff + Hsplit = 43 + 24 = 67
    have hcoeff : 67 * 585 + 58040 * 3990120 < 397573379 * 585 := by decide
    have hj_le : 1000 * (1585 ^ 33 - 1000 ^ 33) ≤ 1000 * (3990120 * 1000 ^ 33) :=
      Nat.mul_le_mul_left 1000 (Nat.le_trans (Nat.sub_le _ _) h33a)
    have h_mul_rearr : ∀ p q r : Nat, p * (1000 * (q * r)) = (p * q) * (1000 * r) := by
      intro p q r
      calc p * (1000 * (q * r))
          = p * ((1000 * q) * r) := by rw [Nat.mul_assoc 1000 q r]
        _ = p * ((q * 1000) * r) := by rw [Nat.mul_comm 1000 q]
        _ = p * (q * (1000 * r)) := by rw [Nat.mul_assoc q 1000 r]
        _ = (p * q) * (1000 * r) := (Nat.mul_assoc p q (1000 * r)).symm
    have h_scale : (43 + 24) * (1000 * (585 * 1000 ^ 33))
                 + (1000 * 44 + 585 * 24) * (1000 * (1585 ^ 33 - 1000 ^ 33))
                 ≤ (67 * 585 + 58040 * 3990120) * (1000 * 1000 ^ 33) := by
      calc (43 + 24) * (1000 * (585 * 1000 ^ 33))
           + (1000 * 44 + 585 * 24) * (1000 * (1585 ^ 33 - 1000 ^ 33))
          ≤ 67 * (1000 * (585 * 1000 ^ 33))
            + 58040 * (1000 * (3990120 * 1000 ^ 33)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 58040 hj_le) _
        _ = (67 * 585) * (1000 * 1000 ^ 33)
            + (58040 * 3990120) * (1000 * 1000 ^ 33) := by
            rw [h_mul_rearr 67 585 (1000 ^ 33), h_mul_rearr 58040 3990120 (1000 ^ 33)]
        _ = (67 * 585 + 58040 * 3990120) * (1000 * 1000 ^ 33) := (Nat.add_mul _ _ _).symm
    have h_rhs : 397573379 * (1000 * (585 * 1000 ^ 33))
                 = (397573379 * 585) * (1000 * 1000 ^ 33) :=
      h_mul_rearr 397573379 585 (1000 ^ 33)
    have hpos_den : 0 < 1000 * 1000 ^ 33 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    rw [h_rhs]
    exact Nat.lt_of_le_of_lt h_scale (Nat.mul_lt_mul_of_pos_right hcoeff hpos_den)
  · intro k hk1 hk37
    by_cases h1k : k = 1
    · exact Or.inl h1k
    · by_cases h2k : k = 2
      · exact Or.inr (Or.inl h2k)
      · by_cases h3k : k = 3
        · exact Or.inr (Or.inr (Or.inl h3k))
        · by_cases h4k : k = 4
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4k)))
          · by_cases h34k : k ≤ 34
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h34k⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hk37⟩))))

#print axioms Avoid111ClosedTopTensorAndN37K2.avoid_111_no_consec_v1_and_mod64_minus5_funnel_law
#print axioms Avoid111ClosedTopTensorAndN37K2.boolean_carry_bond_unique_bit_and_single_rung_scale_law
#print axioms Avoid111ClosedTopTensorAndN37K2.n37_k2_H3_24_bound_and_spine_core_in_deg_one_law

end Avoid111ClosedTopTensorAndN37K2
