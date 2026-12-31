/-!
# Closed-Top Phase 2 Boundary Law: `Zone A ⟺ T_top = S_m`, Closed-MSB `2m`-Bit
# Solid-`"1"`-Wall Reflection, Self-Feeding Shell Flux `F_r`, `3`-Adic Stabilizer `c^(3)_k`,
# Linear Debt Ceiling `R_k < 1` & Exact `D_fresh` Break-Step Compression `2^(∑ v_b) < 2·6^D`

Pure-`Init` Lean 4.29 formalization (zero imports, zero `sorry`, zero `axiom`, zero `Classical.choice`).

Founding anchor:
- `0` = continuing original observer.
- `2` = strictly the binary shift/reflection carrier (never prime).

Attributions:
- Self-contained Pure-Init Lean 4.29 module; backward carry mirror inspired by Mira Cult `collatz-30`.
-/

namespace ClosedTopZoneASpineWallShellFluxAndDFresh

private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : c * a < c * b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have hmul : c * b ≤ c * a := Nat.mul_le_mul_left c hge
    omega

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have hmul : b * c ≤ a * c := Nat.mul_le_mul_right c hge
    omega

/-- Alternating both-free instant-drop spine `S_m = (4^m - 1) / 3`. -/
def spineS (m : Nat) : Nat := (4 ^ m - 1) / 3

/-- Exact inductive predicate for an odd `h`-bit `"00"`-free integer (`h ≥ 1`, MSB = 1, LSB = 1). -/
inductive No00Odd : Nat → Nat → Prop
  | one : No00Odd 1 1
  | three : No00Odd 2 3
  | step01 {h y : Nat} : No00Odd h y → No00Odd (h + 2) (4 * y + 1)
  | step11 {h z : Nat} : No00Odd h z → No00Odd (h + 1) (2 * z + 1)

/-- Minimal odd `"00"`-free integer of bit-length `h` (`S_m` for odd `2m-1`, `2*S_m+1` for even `2m`). -/
def minNo00Odd (h : Nat) : Nat :=
  if h % 2 = 1 then spineS ((h + 1) / 2) else 2 * spineS (h / 2) + 1

private theorem pow4_eq_pow2 (m : Nat) : 4 ^ m = 2 ^ (2 * m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    omega

private theorem three_mul_spineS_add_one (m : Nat) :
    3 * spineS m + 1 = 4 ^ m := by
  have hdiv : 3 ∣ (4 ^ m - 1) := by
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨q, hq⟩
      have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ]
      omega
  have hp : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
  unfold spineS
  rcases hdiv with ⟨q, hq⟩
  rw [hq, Nat.mul_div_cancel_left q (by omega)]
  omega

private theorem spineS_succ (m : Nat) :
    spineS (m + 1) = 4 * spineS m + 1 := by
  have h1 := three_mul_spineS_add_one m
  have h2 := three_mul_spineS_add_one (m + 1)
  rw [Nat.pow_succ] at h2
  omega

private theorem no00Odd_ge_min (h x : Nat) (hx : No00Odd h x) :
    minNo00Odd h ≤ x ∧ x % 2 = 1 := by
  induction hx with
  | one => decide
  | three => decide
  | step01 hsub ih =>
    rename_i h' y
    rcases ih with ⟨hy, _⟩
    refine ⟨?_, by omega⟩
    unfold minNo00Odd at hy ⊢
    by_cases hodd : h' % 2 = 1
    · have hodd2 : (h' + 2) % 2 = 1 := by omega
      simp only [hodd, hodd2, ↓reduceIte] at hy ⊢
      have hidx : (h' + 2 + 1) / 2 = (h' + 1) / 2 + 1 := by omega
      rw [hidx, spineS_succ]
      omega
    · have hodd2 : ¬ ((h' + 2) % 2 = 1) := by omega
      simp only [hodd, hodd2, ↓reduceIte] at hy ⊢
      have hidx : (h' + 2) / 2 = h' / 2 + 1 := by omega
      rw [hidx, spineS_succ]
      omega
  | step11 hsub ih =>
    rename_i h' z
    rcases ih with ⟨hz, _⟩
    refine ⟨?_, by omega⟩
    unfold minNo00Odd at hz ⊢
    by_cases hodd : h' % 2 = 1
    · have hodd1 : ¬ ((h' + 1) % 2 = 1) := by omega
      simp only [hodd, hodd1, ↓reduceIte] at hz ⊢
      have hidx : (h' + 1) / 2 = (h' + 1) / 2 := rfl
      omega
    · have hodd1 : (h' + 1) % 2 = 1 := by omega
      simp only [hodd, hodd1, ↓reduceIte] at hz ⊢
      have hidx : (h' + 1 + 1) / 2 = h' / 2 + 1 := by omega
      rw [hidx, spineS_succ]
      omega

private theorem three_mul_no00_lt_iff (h x : Nat) (hh : 1 ≤ h) (hx : No00Odd h x) :
    3 * x < 2 ^ (h + 1) ↔ (h % 2 = 1 ∧ x = spineS ((h + 1) / 2)) := by
  rcases no00Odd_ge_min h x hx with ⟨hge, hodd_x⟩
  constructor
  · intro hlt
    by_cases hpar : h % 2 = 1
    · refine ⟨hpar, ?_⟩
      unfold minNo00Odd at hge
      simp only [hpar, ↓reduceIte] at hge
      have hm : h + 1 = 2 * ((h + 1) / 2) := by omega
      have hsp := three_mul_spineS_add_one ((h + 1) / 2)
      rw [pow4_eq_pow2, ← hm] at hsp
      have hsp_odd : spineS ((h + 1) / 2) % 2 = 1 := by
        have hpos : 2 ≤ 2 ^ (h + 1) := by
          have : 1 ≤ h + 1 := by omega
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) this
        have heven : 2 ^ (h + 1) % 2 = 0 := by
          rw [Nat.pow_succ]; omega
        omega
      omega
    · unfold minNo00Odd at hge
      simp only [hpar, ↓reduceIte] at hge
      have hm : h = 2 * (h / 2) := by omega
      have hsp := three_mul_spineS_add_one (h / 2)
      rw [pow4_eq_pow2, ← hm] at hsp
      have hp1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
  · rintro ⟨hpar, rfl⟩
    have hm : h + 1 = 2 * ((h + 1) / 2) := by omega
    have hsp := three_mul_spineS_add_one ((h + 1) / 2)
    rw [pow4_eq_pow2, ← hm] at hsp
    omega

/-- Theorem 1: Exact `Zone A ⟺ T_top = S_m` characterization for odd `"00"`-free top heads,
    closed-MSB `2m`-bit solid-`"1"`-wall reflection (`100%` of `Zone A` steps), and exact
    `ℤ[j]` bi-sheet `(M_out, R_out)` step laws (`3x+1` vs `3x-1`). -/
theorem zoneA_top_spine_Sm_closed_msb_wall_and_zj_bisheet_law
    (h T q R m v x' : Nat)
    (hh : 1 ≤ h) (hT_no00 : No00Odd h T)
    (hR_lo : 1 ≤ R) (hR_hi : R < 2 ^ q)
    (hstep : 2 ^ v * x' = 3 * (spineS m * 2 ^ (q + 2) + R) + 1) :
    (3 * T < 2 ^ (h + 1) ↔ (h % 2 = 1 ∧ T = spineS ((h + 1) / 2)))
    ∧ 3 * (spineS m * 2 ^ (q + 2) + R) + 1 = (2 ^ (2 * m) - 1) * 2 ^ (q + 2) + (3 * R + 1)
    ∧ 3 * R + 1 < 2 ^ (q + 2)
    ∧ 3 * (spineS m * 2 ^ (q + 2) + R) + 1 < 2 ^ (2 * m + q + 2)
    ∧ v ≤ q + 1
    ∧ x' / 2 ^ (q + 2 - v) = 2 ^ (2 * m) - 1
    ∧ (∀ x y vx, 1 ≤ vx → 2 ^ vx * y = 3 * x + 1 → x % 2 = 1 → y % 2 = 1 →
        2 ^ vx * ((y + 1) / 2) = 3 * ((x + 1) / 2) + (2 ^ (vx - 1) - 1))
    ∧ (∀ x y vx, 1 ≤ vx → 3 ≤ x → 2 ^ vx * y = 3 * x - 1 → x % 2 = 1 → y % 2 = 1 →
        2 ^ vx * ((y + 1) / 2) + 1 = 3 * ((x + 1) / 2) + (2 ^ (vx - 1) - 1)) := by
  have hsp : 3 * spineS m + 1 = 2 ^ (2 * m) := by
    rw [← pow4_eq_pow2]; exact three_mul_spineS_add_one m
  have hp2m : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega)
  have hq2 : 2 ^ (q + 2) = 4 * 2 ^ q := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  have h3R : 3 * R + 1 < 2 ^ (q + 2) := by rw [hq2]; omega
  have hsplit : 3 * (spineS m * 2 ^ (q + 2) + R) + 1 =
      (2 ^ (2 * m) - 1) * 2 ^ (q + 2) + (3 * R + 1) := by
    have h1 : 3 * spineS m = 2 ^ (2 * m) - 1 := by omega
    calc 3 * (spineS m * 2 ^ (q + 2) + R) + 1
        = (3 * spineS m) * 2 ^ (q + 2) + (3 * R + 1) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]; omega
      _ = (2 ^ (2 * m) - 1) * 2 ^ (q + 2) + (3 * R + 1) := by rw [h1]
  have hzoneA : 3 * (spineS m * 2 ^ (q + 2) + R) + 1 < 2 ^ (2 * m + q + 2) := by
    rw [hsplit]
    have hexp : 2 ^ (2 * m + q + 2) = 2 ^ (2 * m) * 2 ^ (q + 2) := by
      have : 2 * m + q + 2 = 2 * m + (q + 2) := by omega
      rw [this, Nat.pow_add]
    rw [hexp]
    have hsub : (2 ^ (2 * m) - 1) * 2 ^ (q + 2) + 2 ^ (q + 2) = 2 ^ (2 * m) * 2 ^ (q + 2) := by
      calc (2 ^ (2 * m) - 1) * 2 ^ (q + 2) + 2 ^ (q + 2)
          = (2 ^ (2 * m) - 1) * 2 ^ (q + 2) + 1 * 2 ^ (q + 2) := by rw [Nat.one_mul]
        _ = ((2 ^ (2 * m) - 1) + 1) * 2 ^ (q + 2) := by rw [Nat.add_mul]
        _ = 2 ^ (2 * m) * 2 ^ (q + 2) := by rw [Nat.sub_add_cancel hp2m]
    omega
  have hv_le : v ≤ q + 1 := by
    by_cases hle : v ≤ q + 1
    · exact hle
    · have hv_ge : q + 2 ≤ v := by omega
      have hdiv_all : 2 ^ (q + 2) ∣ 2 ^ v * x' := by
        have hpow_div : 2 ^ (q + 2) ∣ 2 ^ v := Nat.pow_dvd_pow 2 hv_ge
        exact Nat.dvd_trans hpow_div (Nat.dvd_mul_right (2 ^ v) x')
      rw [hstep, hsplit] at hdiv_all
      have hdiv_lhs : 2 ^ (q + 2) ∣ (2 ^ (2 * m) - 1) * 2 ^ (q + 2) :=
        Nat.dvd_mul_left (2 ^ (q + 2)) (2 ^ (2 * m) - 1)
      have hdiv_R : 2 ^ (q + 2) ∣ 3 * R + 1 :=
        (Nat.dvd_add_right hdiv_lhs).mp hdiv_all
      have hpos_R : 0 < 3 * R + 1 := by omega
      have hle_R : 2 ^ (q + 2) ≤ 3 * R + 1 := Nat.le_of_dvd hpos_R hdiv_R
      omega
  have hdiv_wall : x' / 2 ^ (q + 2 - v) = 2 ^ (2 * m) - 1 := by
    have hpow_split : 2 ^ (q + 2) = 2 ^ v * 2 ^ (q + 2 - v) := by
      rw [← Nat.pow_add]
      congr 1; omega
    have hdiv_R : 2 ^ v ∣ 3 * R + 1 := by
      have hdiv_all : 2 ^ v ∣ 2 ^ v * x' := Nat.dvd_mul_right (2 ^ v) x'
      rw [hstep, hsplit, hpow_split] at hdiv_all
      have hdiv_l : 2 ^ v ∣ (2 ^ (2 * m) - 1) * (2 ^ v * 2 ^ (q + 2 - v)) := by
        refine ⟨(2 ^ (2 * m) - 1) * 2 ^ (q + 2 - v), ?_⟩
        exact Nat.mul_left_comm (2 ^ (2 * m) - 1) (2 ^ v) (2 ^ (q + 2 - v))
      exact (Nat.dvd_add_right hdiv_l).mp hdiv_all
    rcases hdiv_R with ⟨u, hu⟩
    have hx'_eq : x' = (2 ^ (2 * m) - 1) * 2 ^ (q + 2 - v) + u := by
      have h2v_pos : 0 < 2 ^ v := Nat.pow_pos (by omega)
      have hmul : 2 ^ v * x' = 2 ^ v * ((2 ^ (2 * m) - 1) * 2 ^ (q + 2 - v) + u) := by
        rw [hstep, hsplit, hpow_split, hu]
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm (2 ^ v) (2 ^ (2 * m) - 1)]
        rw [Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left h2v_pos hmul
    have hu_lt : u < 2 ^ (q + 2 - v) := by
      have hmul_lt : 2 ^ v * u < 2 ^ v * 2 ^ (q + 2 - v) := by
        rw [← hu, ← hpow_split]; exact h3R
      exact nat_lt_of_mul_lt_mul_left hmul_lt
    have hs_pos : 0 < 2 ^ (q + 2 - v) := Nat.pow_pos (by omega)
    rw [hx'_eq, Nat.add_comm, Nat.mul_comm (2 ^ (2 * m) - 1), Nat.add_mul_div_left u _ hs_pos]
    rw [Nat.div_eq_of_lt hu_lt, Nat.zero_add]
  refine ⟨three_mul_no00_lt_iff h T hh hT_no00, hsplit, h3R, hzoneA, hv_le, hdiv_wall, ?_, ?_⟩
  · intro x y vx hvx hst hxo hyo
    have hpv : 2 ^ vx = 2 * 2 ^ (vx - 1) := by
      have h1 : vx = (vx - 1) + 1 := by omega
      calc 2 ^ vx = 2 ^ ((vx - 1) + 1) := by rw [← h1]
        _ = 2 ^ (vx - 1) * 2 := Nat.pow_succ 2 (vx - 1)
        _ = 2 * 2 ^ (vx - 1) := Nat.mul_comm _ _
    have hp1 : 1 ≤ 2 ^ (vx - 1) := Nat.one_le_pow (vx - 1) 2 (by omega)
    have hmul2 : 2 * (2 ^ vx * ((y + 1) / 2)) = 2 * (3 * ((x + 1) / 2) + (2 ^ (vx - 1) - 1)) := by
      have hy2 : 2 * ((y + 1) / 2) = y + 1 := by omega
      have hx2 : 2 * ((x + 1) / 2) = x + 1 := by omega
      calc 2 * (2 ^ vx * ((y + 1) / 2))
          = 2 ^ vx * (2 * ((y + 1) / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ vx), Nat.mul_assoc]
        _ = 2 ^ vx * (y + 1) := by rw [hy2]
        _ = 2 ^ vx * y + 2 ^ vx := by rw [Nat.mul_add, Nat.mul_one]
        _ = 3 * x + 1 + 2 * 2 ^ (vx - 1) := by rw [hst, hpv]
        _ = 2 * (3 * ((x + 1) / 2) + (2 ^ (vx - 1) - 1)) := by omega
    omega
  · intro x y vx hvx hx3 hst hxo hyo
    have hpv : 2 ^ vx = 2 * 2 ^ (vx - 1) := by
      have h1 : vx = (vx - 1) + 1 := by omega
      calc 2 ^ vx = 2 ^ ((vx - 1) + 1) := by rw [← h1]
        _ = 2 ^ (vx - 1) * 2 := Nat.pow_succ 2 (vx - 1)
        _ = 2 * 2 ^ (vx - 1) := Nat.mul_comm _ _
    have hp1 : 1 ≤ 2 ^ (vx - 1) := Nat.one_le_pow (vx - 1) 2 (by omega)
    have hmul2 : 2 * (2 ^ vx * ((y + 1) / 2) + 1) = 2 * (3 * ((x + 1) / 2) + (2 ^ (vx - 1) - 1)) := by
      have hy2 : 2 * ((y + 1) / 2) = y + 1 := by omega
      have hx2 : 2 * ((x + 1) / 2) = x + 1 := by omega
      calc 2 * (2 ^ vx * ((y + 1) / 2) + 1)
          = 2 ^ vx * (2 * ((y + 1) / 2)) + 2 := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ vx), Nat.mul_assoc]
        _ = 2 ^ vx * (y + 1) + 2 := by rw [hy2]
        _ = 2 ^ vx * y + 2 ^ vx + 2 := by rw [Nat.mul_add, Nat.mul_one]
        _ = (3 * x - 1) + 2 * 2 ^ (vx - 1) + 2 := by rw [hst, hpv]
        _ = 2 * (3 * ((x + 1) / 2) + (2 ^ (vx - 1) - 1)) := by omega
    omega

/-- Theorem 2: Closed-top shell-closure residue determination (`O_next = C_r * 2^{-dS} mod 3^dk`),
    exact open-vs-closed top-boundary flux cancellation `F_r = 3^(k0+dk) * delta_r`, and
    exact `SinglePath` integer gap identity `x_k - floor(z_k) = floor(3^k*(n0-1)/2^Sk) + 1`. -/
theorem closed_top_shell_closure_flux_cancellation_and_singlepath_gap_law
    (dk dS k0 O_r O_next X_next C_r delta_r n0 x_k : Nat)
    (hclosed : 2 ^ dS * O_next = 3 ^ dk * O_r + C_r)
    (hopen : 2 ^ dS * X_next = 3 ^ dk * O_r + C_r + 3 ^ (k0 + dk) * delta_r)
    (hsp_eq : 2 ^ dS * x_k = 3 ^ dk * n0 + C_r)
    (hn0 : 1 ≤ n0)
    (hndiv : (3 ^ dk * (n0 - 1)) % 2 ^ dS ≠ 0) :
    (2 ^ dS * O_next) % 3 ^ dk = C_r % 3 ^ dk
    ∧ 2 ^ dS * X_next - (3 ^ dk * O_r + C_r) = 3 ^ (k0 + dk) * delta_r
    ∧ (delta_r = 0 ↔ X_next = O_next)
    ∧ (0 < delta_r → O_next < X_next)
    ∧ x_k = (3 ^ dk + C_r) / 2 ^ dS + (3 ^ dk * (n0 - 1)) / 2 ^ dS + 1 := by
  have h2pos : 0 < 2 ^ dS := Nat.pow_pos (by omega)
  have h3pos : 0 < 3 ^ (k0 + dk) := Nat.pow_pos (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hclosed, Nat.add_comm, Nat.add_mul_mod_self_left]
  · omega
  · constructor
    · intro hd0
      rw [hd0, Nat.mul_zero, Nat.add_zero, ← hclosed] at hopen
      exact Nat.eq_of_mul_eq_mul_left h2pos hopen
    · intro heq
      rw [heq, hclosed] at hopen
      have h0 : 3 ^ (k0 + dk) * delta_r = 0 := by omega
      rcases Nat.mul_eq_zero.mp h0 with h3 | hd
      · omega
      · exact hd
  · intro hdpos
    have hmul_pos : 0 < 3 ^ (k0 + dk) * delta_r := Nat.mul_pos h3pos hdpos
    have hlt : 2 ^ dS * O_next < 2 ^ dS * X_next := by omega
    exact nat_lt_of_mul_lt_mul_left hlt
  · have hsum : (3 ^ dk + C_r) + 3 ^ dk * (n0 - 1) = 2 ^ dS * x_k := by
      have h1 : 3 ^ dk * n0 = 3 ^ dk + 3 ^ dk * (n0 - 1) := by
        calc 3 ^ dk * n0
            = 3 ^ dk * (1 + (n0 - 1)) := by rw [Nat.add_sub_cancel' hn0]
          _ = 3 ^ dk * 1 + 3 ^ dk * (n0 - 1) := Nat.mul_add _ _ _
          _ = 3 ^ dk + 3 ^ dk * (n0 - 1) := by rw [Nat.mul_one]
      omega
    have hmod_a := Nat.div_add_mod (3 ^ dk + C_r) (2 ^ dS)
    have hmod_b := Nat.div_add_mod (3 ^ dk * (n0 - 1)) (2 ^ dS)
    have ha_lt : (3 ^ dk + C_r) % 2 ^ dS < 2 ^ dS := Nat.mod_lt _ h2pos
    have hb_lt : (3 ^ dk * (n0 - 1)) % 2 ^ dS < 2 ^ dS := Nat.mod_lt _ h2pos
    have hrem_sum : (3 ^ dk + C_r) % 2 ^ dS + (3 ^ dk * (n0 - 1)) % 2 ^ dS = 2 ^ dS := by
      have hcomb : 2 ^ dS * ((3 ^ dk + C_r) / 2 ^ dS + (3 ^ dk * (n0 - 1)) / 2 ^ dS) +
          ((3 ^ dk + C_r) % 2 ^ dS + (3 ^ dk * (n0 - 1)) % 2 ^ dS) = 2 ^ dS * x_k := by
        rw [Nat.mul_add]
        omega
      have hdvd : 2 ^ dS ∣ ((3 ^ dk + C_r) % 2 ^ dS + (3 ^ dk * (n0 - 1)) % 2 ^ dS) := by
        have h1 : 2 ^ dS ∣ 2 ^ dS * x_k := Nat.dvd_mul_right _ _
        rw [← hcomb] at h1
        exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).mp h1
      rcases hdvd with ⟨t, ht⟩
      cases t with
      | zero => omega
      | succ t' =>
        cases t' with
        | zero =>
          rw [Nat.mul_one] at ht
          exact ht
        | succ t'' =>
          have hge2 : 2 ≤ t'' + 1 + 1 := by omega
          have hmul : 2 ^ dS * 2 ≤ 2 ^ dS * (t'' + 1 + 1) := Nat.mul_le_mul_left _ hge2
          omega
    have hmul_eq : 2 ^ dS * x_k =
        2 ^ dS * ((3 ^ dk + C_r) / 2 ^ dS + (3 ^ dk * (n0 - 1)) / 2 ^ dS + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.eq_of_mul_eq_mul_left h2pos hmul_eq

/-- Exact inductive carry sum `C_k` for halving sequence `v`, plus cumulative `S_k`. -/
def sumS (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumS v k + v k

def carryC (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * carryC v k + 2 ^ sumS v k

private theorem carryC_lt_linear_ceiling (v : Nat → Nat) (k : Nat)
    (hk : 2 ≤ k) (hj0 : ∀ j, 1 ≤ j → j < k → 2 ^ sumS v j < 3 ^ j) :
    carryC v k < k * 3 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        -- Base case k = 2: C_2 = 3 + 2^(v 0) < 3 + 3 = 6 = 2 * 3^1
        have h1 : 2 ^ sumS v 1 < 3 ^ 1 := hj0 1 (by omega) (by omega)
        simp only [carryC, sumS, Nat.pow_zero, Nat.mul_zero, Nat.zero_add] at h1 ⊢
        omega
      | succ t =>
        have hprev : carryC v (t + 2) < (t + 2) * 3 ^ (t + 1) :=
          ih (by omega) (fun j hj1 hj2 => hj0 j hj1 (by omega))
        have hlast : 2 ^ sumS v (t + 2) < 3 ^ (t + 2) := hj0 (t + 2) (by omega) (by omega)
        rw [carryC]
        have h3 : 3 * ((t + 2) * 3 ^ (t + 1)) = (t + 2) * 3 ^ (t + 2) := by
          calc 3 * ((t + 2) * 3 ^ (t + 1))
              = (t + 2) * (3 ^ (t + 1) * 3) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 3 (t + 2), Nat.mul_assoc, Nat.mul_comm 3 (3 ^ (t + 1))]
            _ = (t + 2) * 3 ^ (t + 2) := by rw [← Nat.pow_succ]
        have hadd : (t + 2) * 3 ^ (t + 2) + 3 ^ (t + 2) = (t + 3) * 3 ^ (t + 2) := by
          calc (t + 2) * 3 ^ (t + 2) + 3 ^ (t + 2)
              = (t + 2) * 3 ^ (t + 2) + 1 * 3 ^ (t + 2) := by rw [Nat.one_mul]
            _ = ((t + 2) + 1) * 3 ^ (t + 2) := by rw [← Nat.add_mul]
            _ = (t + 3) * 3 ^ (t + 2) := rfl
        have hmul3 : 3 * carryC v (t + 2) < 3 * ((t + 2) * 3 ^ (t + 1)) :=
          Nat.mul_lt_mul_of_pos_left hprev (by omega)
        have hgoal : 3 * carryC v (t + 2) + 2 ^ sumS v (t + 2) < (t + 3) * 3 ^ (t + 2) := by
          omega
        exact hgoal

/-- Theorem 3: `3`-adic carry stabilizer step-flux & monotonicity (`c^(3)_k ≤ c^(3)_{k+1}`),
    exact linear closed-top carry-debt ceiling (`C_k < k·3^(k-1)` for `k ≥ 2` under `j*(2) = 0`),
    and exact `D_fresh` break-step compression `2^(∑ v_b) < 2·6^D` (all clean-run lengths cancel!). -/
theorem c3_stabilizer_linear_debt_and_dfresh_break_cap_law
    (v : Nat → Nat) (k Sk vk n0 xk Xk Xk1 c3k c3k1 D sumM sumSrun sumVb : Nat)
    (hk2 : 2 ≤ k)
    (hj0_all : ∀ j, 1 ≤ j → j < k → 2 ^ sumS v j < 3 ^ j)
    (hstep_X : 2 ^ Sk * Xk = carryC v k + 3 ^ k * c3k)
    (hstep_X1 : 2 ^ (Sk + vk) * Xk1 = (3 * carryC v k + 2 ^ Sk) + 3 ^ (k + 1) * c3k1)
    (hrealize : 3 * Xk + 1 ≤ 2 ^ vk * Xk1)
    (horbit : 2 ^ Sk * xk = 3 ^ k * n0 + carryC v k)
    (hk_split : k = D + sumM)
    (hS_split : Sk = sumVb + sumSrun)
    (hruns : 3 ^ sumM < 2 ^ (D + 1 + sumSrun))
    (hj0_k : 2 ^ Sk < 3 ^ k) :
    (3 ^ (k + 1) * c3k1 = 3 ^ (k + 1) * c3k + 2 ^ Sk * (2 ^ vk * Xk1 - (3 * Xk + 1)))
    ∧ c3k ≤ c3k1
    ∧ carryC v k < k * 3 ^ (k - 1)
    ∧ (3 ^ k * n0 ≤ 2 ^ Sk * xk ∧ 2 ^ Sk * xk < 3 ^ k * n0 + k * 3 ^ (k - 1))
    ∧ 2 ^ sumVb < 2 * 6 ^ D := by
  have hflux : 3 ^ (k + 1) * c3k1 = 3 ^ (k + 1) * c3k + 2 ^ Sk * (2 ^ vk * Xk1 - (3 * Xk + 1)) := by
    have h1 : 3 * (2 ^ Sk * Xk) = 3 * carryC v k + 3 ^ (k + 1) * c3k := by
      rw [hstep_X, Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3]
    have h2 : 2 ^ (Sk + vk) * Xk1 = 2 ^ Sk * (2 ^ vk * Xk1) := by
      rw [Nat.pow_add, Nat.mul_assoc]
    have h3 : 2 ^ Sk * (3 * Xk + 1) = 3 * (2 ^ Sk * Xk) + 2 ^ Sk := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ Sk) 3, Nat.mul_assoc]
    have h4 : 2 ^ Sk * (2 ^ vk * Xk1 - (3 * Xk + 1)) + 2 ^ Sk * (3 * Xk + 1) = 2 ^ Sk * (2 ^ vk * Xk1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hrealize]
    omega
  have hmono : c3k ≤ c3k1 := by
    have h3pos : 0 < 3 ^ (k + 1) := Nat.pow_pos (by omega)
    have hle : 3 ^ (k + 1) * c3k ≤ 3 ^ (k + 1) * c3k1 := by omega
    exact Nat.le_of_mul_le_mul_left hle h3pos
  have hceil : carryC v k < k * 3 ^ (k - 1) := carryC_lt_linear_ceiling v k hk2 hj0_all
  have hcap : 2 ^ sumVb < 2 * 6 ^ D := by
    have hchain : 2 ^ sumVb * 2 ^ sumSrun < 3 ^ D * 2 ^ (D + 1 + sumSrun) := by
      calc 2 ^ sumVb * 2 ^ sumSrun
          = 2 ^ Sk := by rw [← Nat.pow_add, ← hS_split]
        _ < 3 ^ k := hj0_k
        _ = 3 ^ D * 3 ^ sumM := by rw [hk_split, Nat.pow_add]
        _ < 3 ^ D * 2 ^ (D + 1 + sumSrun) := Nat.mul_lt_mul_of_pos_left hruns (Nat.pow_pos (by omega))
    have h6 : 3 ^ D * 2 ^ (D + 1 + sumSrun) = (2 * 6 ^ D) * 2 ^ sumSrun := by
      have hpow6 : 6 ^ D = 2 ^ D * 3 ^ D := by
        rw [show (6 : Nat) = 2 * 3 by rfl, Nat.mul_pow]
      have hpow2 : 2 ^ (D + 1 + sumSrun) = 2 * 2 ^ D * 2 ^ sumSrun := by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_comm (2 ^ D) 2]
      rw [hpow6, hpow2]
      calc 3 ^ D * (2 * 2 ^ D * 2 ^ sumSrun)
          = (3 ^ D * (2 * 2 ^ D)) * 2 ^ sumSrun := by rw [← Nat.mul_assoc]
        _ = (2 * (2 ^ D * 3 ^ D)) * 2 ^ sumSrun := by
          congr 1
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ D) 2, Nat.mul_assoc, Nat.mul_comm (3 ^ D) (2 ^ D)]
    rw [h6] at hchain
    exact nat_lt_of_mul_lt_mul_right hchain
  exact ⟨hflux, hmono, hceil, ⟨by omega, by omega⟩, hcap⟩

/-! ### `[OPEN]` Phase-2 Converse Challenge Specifications (Pure `Prop`, Zero `sorry` / Zero `axiom`) -/

/-- Exact `[OPEN]` Converse Target 1: No infinite surviving closed-top shell chain (`F_r = 0`). -/
def NoInfiniteSurvivingClosedTopShellChain : Prop :=
  ∀ (O dk dS C : Nat → Nat),
    (∀ r, 1 ≤ O r ∧ O r % 2 = 1 ∧ O r < 2 ^ dS r) →
    (∀ r, 2 ^ dS r * O (r + 1) = 3 ^ dk r * O r + C r ∧ O (r + 1) < 3 ^ dk r) →
    (∀ r, 2 ^ dS r < 3 ^ dk r) →
    False

/-- Exact `[OPEN]` Converse Target 2: No stabilized closed-top `c^(3)_k = n_0` staying in `j*(2) = 0`. -/
def NoStabilizedC3ClosedTopJ0Forever : Prop :=
  ∀ (n0 k0 : Nat) (v X : Nat → Nat),
    1 ≤ n0 → n0 % 2 = 1 → (∀ i, 1 ≤ v i) →
    (∀ k, k0 ≤ k → 2 ^ sumS v k * X k = carryC v k + 3 ^ k * n0 ∧ X k < 3 ^ k) →
    (∀ k, 1 ≤ k → 2 ^ sumS v k < 3 ^ k) →
    False

#print axioms ClosedTopZoneASpineWallShellFluxAndDFresh.zoneA_top_spine_Sm_closed_msb_wall_and_zj_bisheet_law
#print axioms ClosedTopZoneASpineWallShellFluxAndDFresh.closed_top_shell_closure_flux_cancellation_and_singlepath_gap_law
#print axioms ClosedTopZoneASpineWallShellFluxAndDFresh.c3_stabilizer_linear_debt_and_dfresh_break_cap_law

end ClosedTopZoneASpineWallShellFluxAndDFresh
