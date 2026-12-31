/-!
# Tri-Completion Two-Sided Container, 3-Adic Octave-Flip Renewal & Polarity-Dual Rail Laws (Lean #46)

Pure-`Init` Lean 4.29 module (zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `Classical.choice`; strictly `[propext, Quot.sound]`).

Founding Anchor: `0` = continuing original observer; `2` = strictly the binary shift/reflection
carrier (never treated or called a prime).

Theorems proved:
1. `two_sided_parent_container_law`:
   For ANY closed-top Syracuse shell starting from `O0` with `2^(b-1) <= O0 < 2^b` (`b >= 1`),
   consisting of a prefix chain `vs_pre` with `sumList vs_pre < b` followed by a closing step `v_last`
   with `sumList vs_pre + v_last = b + e` (`k = vs_pre.length + 1`):
     `3^k < 2^(e + 1) * O1  ∧  2^(e + 1) * O1 < 2 * 3^k`
   (equivalently `3^k / 2^(e + 1) < O1 < 3^k / 2^e`), forcing overshoot `e` to be a
   deterministic function of `(k, O1)`.
2. `three_adic_octave_flip_and_mod9_pf_exclusion_law`:
   For every Syracuse step `2^v * x' = 3 * x + 1`:
   - `x' % 3 ≠ 0` and `x' % 3 = 2^v % 3` (`1` when `v` is even, `2` when `v` is odd),
     so incrementing overshoot `e` in `v = A + e` flips `x' % 3` (`1 ↔ 2`) on every octave.
   - Whenever `x % 3 ≠ 0` (forced at every step `k >= 2`), `(2^v * x') % 9 ≠ 1`,
     proving the exact algebraic root of the `mod 9` period-6 Perron-Frobenius rotation.
3. `polarity_dual_triple_triple_macro_rails_law`:
   Exact closed-form macro-jump laws for all three 2-adic fixed-point rails:
   - `M1` (`-1` Inverse Triple-Triple, `"1"^m`): `m` steps of `T_1(x) = (3x+1)/2` on `q * 2^m - 1`
     (`q >= 1`) land on `3^m * q - 1` (imprinting `3^m ∣ (x_m + 1)`).
   - `P1` (`+1` Forward Triple-Triple, `"0"^{2m}`): `m` steps of `T_2(x) = (3x+1)/4` on
     `q * 2^(2*m + r + 1) + 1` land on `3^m * q * 2^(r + 1) + 1`.
   - `R3` (`1/5` `Log 1-2-3` Period-4 Rail, `"0011"`): exact identity
     `5 * (3 * x + 1) = 3 * (5 * x - 1) + 8`, proving that whenever `5 * x = 2^w * u + 1`
     with `w >= 4` and `u % 2 = 1`, `8 ∣ (3 * x + 1)`, `((3 * x + 1) / 8) % 2 = 1` (exact `v_2 = 3`),
     and `m` iterated `a = 3` steps for `3 * m < w` satisfy `5 * x_m = 3^m * 2^(w - 3 * m) * u + 1`.
-/

namespace TriCompletionContainerAndPolarityRail

/-! ### Helper Arithmetic Lemmas (Pure-`Init`, constructive) -/

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih Nat.zero_lt_two

private theorem lt_of_mul_lt_mul_left_pure {c a b : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd (Nat.mul_le_mul_left c hge) (Nat.not_le_of_gt h)

/-! ### Section 1: Exact Two-Sided Parent Container Theorem -/

/-- Exact relational predicate for a Syracuse trajectory of odd steps with shift list `vs`. -/
inductive SyrChain : Nat → Nat → List Nat → Prop
  | nil (x : Nat) : SyrChain x x []
  | cons {x y z v : Nat} {vs : List Nat}
      (hv : 1 ≤ v) (hstep : 2 ^ v * y = 3 * x + 1) (htail : SyrChain y z vs) :
      SyrChain x z (v :: vs)

def sumList : List Nat → Nat
  | [] => 0
  | v :: vs => v + sumList vs

private theorem syrChain_lower_weak :
    ∀ {vs : List Nat} {x y : Nat},
      SyrChain x y vs → 3 ^ vs.length * x ≤ 2 ^ sumList vs * y := by
  intro vs
  induction vs with
  | nil =>
    intro x y hch
    cases hch
    change 3 ^ 0 * x ≤ 2 ^ 0 * x
    rw [Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl x
  | cons v rest ih =>
    intro x y hch
    cases hch with
    | @cons _ y1 _ _ _ _ hstep htail =>
      have hrec := ih htail
      have hlen : (v :: rest).length = rest.length + 1 := rfl
      have hsum : sumList (v :: rest) = v + sumList rest := rfl
      rw [hlen, hsum, Nat.pow_succ, Nat.pow_add]
      have h1 : 3 ^ rest.length * (3 * x) ≤ 3 ^ rest.length * (3 * x + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ (3 * x))
      rw [← hstep] at h1
      have h2 : 2 ^ v * (3 ^ rest.length * y1) ≤ 2 ^ v * (2 ^ sumList rest * y) :=
        Nat.mul_le_mul_left _ hrec
      have h3 : 3 ^ rest.length * 3 * x = 3 ^ rest.length * (3 * x) := Nat.mul_assoc _ _ _
      have h4 : 3 ^ rest.length * (2 ^ v * y1) = 2 ^ v * (3 ^ rest.length * y1) :=
        Nat.mul_left_comm _ _ _
      have h5 : 2 ^ v * 2 ^ sumList rest * y = 2 ^ v * (2 ^ sumList rest * y) :=
        Nat.mul_assoc _ _ _
      rw [h3, h5]
      exact Nat.le_trans h1 (by rw [h4]; exact h2)

/-- Generalized strict upper-defect preservation BEFORE closure:
    If `x < A * 2^M` and `sumList vs <= M`, then `y < 3^vs.length * A * 2^(M - sumList vs)`. -/
private theorem syrChain_upper_before_close :
    ∀ {vs : List Nat} {x y A M : Nat},
      SyrChain x y vs → x < A * 2 ^ M → sumList vs ≤ M →
      y < 3 ^ vs.length * A * 2 ^ (M - sumList vs) := by
  intro vs
  induction vs with
  | nil =>
    intro x y A M hch hx _
    cases hch
    change x < 3 ^ 0 * A * 2 ^ (M - 0)
    rw [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    exact hx
  | cons v rest ih =>
    intro x y A M hch hx hle
    cases hch with
    | @cons _ y1 _ _ _ _ hstep htail =>
      have hsum : sumList (v :: rest) = v + sumList rest := rfl
      rw [hsum] at hle
      have hv_le : v ≤ M := Nat.le_trans (Nat.le_add_right v (sumList rest)) hle
      have hsplit : 2 ^ M = 2 ^ v * 2 ^ (M - v) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hv_le]
      have h3x1_base : 3 * x + 1 < 3 * (A * 2 ^ M) := by
        have h1 : 3 * (x + 1) ≤ 3 * (A * 2 ^ M) := Nat.mul_le_mul_left 3 hx
        have h2 : 3 * x + 1 < 3 * (x + 1) := by
          rw [Nat.mul_add]
          exact Nat.add_lt_add_left (by decide : 1 < 3 * 1) (3 * x)
        exact Nat.lt_of_lt_of_le h2 h1
      have h3x1 : 3 * x + 1 < 3 * A * 2 ^ M := by
        rw [Nat.mul_assoc]
        exact h3x1_base
      rw [← hstep, hsplit] at h3x1
      have h3x1' : 2 ^ v * y1 < 2 ^ v * (3 * A * 2 ^ (M - v)) := by
        have hrew : 3 * A * (2 ^ v * 2 ^ (M - v)) = 2 ^ v * (3 * A * 2 ^ (M - v)) :=
          Nat.mul_left_comm _ _ _
        rw [← hrew]
        exact h3x1
      have hy1 : y1 < (3 * A) * 2 ^ (M - v) := lt_of_mul_lt_mul_left_pure h3x1'
      have hrest_le : sumList rest ≤ M - v := by
        rw [Nat.add_comm] at hle
        exact Nat.le_sub_of_add_le hle
      have hrec := ih htail hy1 hrest_le
      have hlen : (v :: rest).length = rest.length + 1 := rfl
      have hsub : M - v - sumList rest = M - (v + sumList rest) := Nat.sub_sub M v (sumList rest)
      rw [hlen, hsum, ← hsub, Nat.pow_succ]
      have hcoef : 3 ^ rest.length * 3 * A = 3 ^ rest.length * (3 * A) := Nat.mul_assoc _ _ _
      rw [hcoef]
      exact hrec

/-- **Theorem 1: Exact Two-Sided Parent Container Law.**
    Every closed-top Shell-1 survivor `O1` from `2^(b-1) <= O0 < 2^b` (`b >= 1`) closing at
    step `k = vs_pre.length + 1` with `S_pre = sumList vs_pre < b` and `S_pre + v_last = b + e`
    satisfies `3^k < 2^(e + 1) * O1 < 2 * 3^k` (equivalently `3^k / 2^(e+1) < O1 < 3^k / 2^e`),
    making `e` a unique deterministic function of `(k, O1)`. -/
theorem two_sided_parent_container_law
    (b e O0 x_pre O1 v_last : Nat) (vs_pre : List Nat)
    (hb : 1 ≤ b)
    (hlo : 2 ^ (b - 1) ≤ O0)
    (hhi : O0 < 2 ^ b)
    (hpre : SyrChain O0 x_pre vs_pre)
    (hpre_lt : sumList vs_pre < b)
    (hclose_sum : sumList vs_pre + v_last = b + e)
    (hclose_step : 2 ^ v_last * O1 = 3 * x_pre + 1) :
    3 ^ (vs_pre.length + 1) < 2 ^ (e + 1) * O1 ∧
    2 ^ (e + 1) * O1 < 2 * 3 ^ (vs_pre.length + 1) := by
  let S_pre := sumList vs_pre
  let k_pre := vs_pre.length
  constructor
  · -- Lower bound: 3^(k_pre + 1) < 2^(e + 1) * O1
    have hweak : 3 ^ k_pre * O0 ≤ 2 ^ S_pre * x_pre := syrChain_lower_weak hpre
    have hmul3 : 3 ^ (k_pre + 1) * O0 ≤ 2 ^ S_pre * (3 * x_pre) := by
      rw [Nat.pow_succ]
      have h1 : 3 * (3 ^ k_pre * O0) ≤ 3 * (2 ^ S_pre * x_pre) := Nat.mul_le_mul_left 3 hweak
      have hl : 3 ^ k_pre * 3 * O0 = 3 * (3 ^ k_pre * O0) := by
        rw [Nat.mul_comm (3 ^ k_pre) 3, Nat.mul_assoc]
      have hr : 2 ^ S_pre * (3 * x_pre) = 3 * (2 ^ S_pre * x_pre) := Nat.mul_left_comm _ _ _
      rw [hl, hr]
      exact h1
    have hstrict : 2 ^ S_pre * (3 * x_pre) < 2 ^ S_pre * (3 * x_pre + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (3 * x_pre)) (pow2_pos S_pre)
    have htot : 3 ^ (k_pre + 1) * O0 < 2 ^ (b + e) * O1 := by
      have htmp := Nat.lt_of_le_of_lt hmul3 hstrict
      rw [← hclose_step, ← Nat.mul_assoc, ← Nat.pow_add, hclose_sum] at htmp
      exact htmp
    have hbase : 3 ^ (k_pre + 1) * 2 ^ (b - 1) ≤ 3 ^ (k_pre + 1) * O0 :=
      Nat.mul_le_mul_left _ hlo
    have hcomb : 3 ^ (k_pre + 1) * 2 ^ (b - 1) < 2 ^ (b + e) * O1 :=
      Nat.lt_of_le_of_lt hbase htot
    have hpow : b + e = (b - 1) + (e + 1) := by
      calc b + e = (b - 1 + 1) + e := by rw [Nat.sub_add_cancel hb]
        _ = (b - 1) + (1 + e) := Nat.add_assoc _ _ _
        _ = (b - 1) + (e + 1) := by rw [Nat.add_comm 1 e]
    have hrhs : 2 ^ (b + e) * O1 = 2 ^ (b - 1) * (2 ^ (e + 1) * O1) := by
      rw [hpow, Nat.pow_add, Nat.mul_assoc]
    have hlhs : 3 ^ (k_pre + 1) * 2 ^ (b - 1) = 2 ^ (b - 1) * 3 ^ (k_pre + 1) :=
      Nat.mul_comm _ _
    rw [hlhs, hrhs] at hcomb
    exact lt_of_mul_lt_mul_left_pure hcomb
  · -- Upper bound: 2^(e + 1) * O1 < 2 * 3^(k_pre + 1), equivalently 2^e * O1 < 3^(k_pre + 1)
    have hpre_up : x_pre < 3 ^ k_pre * 1 * 2 ^ (b - S_pre) :=
      syrChain_upper_before_close hpre (by rw [Nat.one_mul]; exact hhi) (Nat.le_of_lt hpre_lt)
    have hpre_up' : x_pre < 3 ^ k_pre * 2 ^ (b - S_pre) := by
      rw [Nat.mul_one] at hpre_up
      exact hpre_up
    have hlast : 2 ^ v_last * O1 < 3 ^ (k_pre + 1) * 2 ^ (b - S_pre) := by
      rw [hclose_step, Nat.pow_succ]
      have hrew : 3 ^ k_pre * 3 * 2 ^ (b - S_pre) = 3 * (3 ^ k_pre * 2 ^ (b - S_pre)) := by
        rw [Nat.mul_comm (3 ^ k_pre) 3, Nat.mul_assoc]
      rw [hrew]
      have h1 : 3 * (x_pre + 1) ≤ 3 * (3 ^ k_pre * 2 ^ (b - S_pre)) :=
        Nat.mul_le_mul_left 3 hpre_up'
      have h2 : 3 * x_pre + 1 < 3 * (x_pre + 1) := by
        rw [Nat.mul_add]
        exact Nat.add_lt_add_left (by decide : 1 < 3 * 1) (3 * x_pre)
      exact Nat.lt_of_lt_of_le h2 h1
    have hmul : 2 ^ S_pre * (2 ^ v_last * O1) < 2 ^ S_pre * (3 ^ (k_pre + 1) * 2 ^ (b - S_pre)) :=
      Nat.mul_lt_mul_of_pos_left hlast (pow2_pos S_pre)
    have hl : 2 ^ S_pre * (2 ^ v_last * O1) = 2 ^ b * (2 ^ e * O1) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, hclose_sum, Nat.pow_add, Nat.mul_assoc]
    have hr : 2 ^ S_pre * (3 ^ (k_pre + 1) * 2 ^ (b - S_pre)) = 2 ^ b * 3 ^ (k_pre + 1) := by
      calc 2 ^ S_pre * (3 ^ (k_pre + 1) * 2 ^ (b - S_pre))
          = 3 ^ (k_pre + 1) * (2 ^ S_pre * 2 ^ (b - S_pre)) := by rw [Nat.mul_left_comm]
        _ = 3 ^ (k_pre + 1) * 2 ^ b := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hpre_lt)]
        _ = 2 ^ b * 3 ^ (k_pre + 1) := Nat.mul_comm _ _
    rw [hl, hr] at hmul
    have hfin : 2 ^ e * O1 < 3 ^ (k_pre + 1) := lt_of_mul_lt_mul_left_pure hmul
    have h2 : 2 ^ (e + 1) * O1 = 2 * (2 ^ e * O1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_left hfin Nat.zero_lt_two

/-! ### Section 2: Exact 3-Adic Octave-Flip & Mod-9 Perron-Frobenius Exclusion Law -/

private theorem pow2_mod3_even_odd (v : Nat) :
    (v % 2 = 0 → 2 ^ v % 3 = 1) ∧ (v % 2 = 1 → 2 ^ v % 3 = 2) := by
  induction v with
  | zero =>
    constructor
    · intro _; rfl
    · intro h; omega
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    constructor
    · intro h
      have hk : k % 2 = 1 := by omega
      have h2k : 2 ^ k % 3 = 2 := ho hk
      rw [Nat.pow_succ, Nat.mul_mod, h2k]
    · intro h
      have hk : k % 2 = 0 := by omega
      have h2k : 2 ^ k % 3 = 1 := he hk
      rw [Nat.pow_succ, Nat.mul_mod, h2k]

/-- **Theorem 2: Exact 3-Adic Octave-Flip & Mod-9 Perron-Frobenius Exclusion Law.**
    1. Every Syracuse output `x'` satisfies `x' % 3 ≠ 0` and `x' % 3 = 2^v % 3`
       (`1` for even `v`, `2` for odd `v`), proving that incrementing overshoot `e` by `1`
       flips `x' % 3` between `1` and `2` on every dyadic octave.
    2. Whenever `x % 3 ≠ 0` (guaranteed for all steps `k >= 2`), `(2^v * x') % 9 ≠ 1`,
       which forbids one `v mod 6` class per residue `mod 9` and drives the `mod 9` rotation. -/
theorem three_adic_octave_flip_and_mod9_pf_exclusion_law
    (v x x' : Nat) (hstep : 2 ^ v * x' = 3 * x + 1) :
    x' % 3 ≠ 0 ∧
    x' % 3 = 2 ^ v % 3 ∧
    (v % 2 = 0 → x' % 3 = 1) ∧
    (v % 2 = 1 → x' % 3 = 2) ∧
    (x % 3 ≠ 0 → (2 ^ v * x') % 9 ≠ 1) := by
  have hmod3 : (2 ^ v * x') % 3 = 1 := by
    rw [hstep]
    omega
  have hpow := pow2_mod3_even_odd v
  have h2v_cases : 2 ^ v % 3 = 1 ∨ 2 ^ v % 3 = 2 := by
    have hp : v % 2 = 0 ∨ v % 2 = 1 := by omega
    cases hp with
    | inl h0 => exact Or.inl (hpow.1 h0)
    | inr h1 => exact Or.inr (hpow.2 h1)
  have hmul3 : ((2 ^ v % 3) * (x' % 3)) % 3 = 1 := by
    rw [← Nat.mul_mod]
    exact hmod3
  have hx'_eq : x' % 3 = 2 ^ v % 3 := by
    cases h2v_cases with
    | inl h1 =>
      rw [h1] at hmul3 ⊢
      omega
    | inr h2 =>
      rw [h2] at hmul3 ⊢
      omega
  refine ⟨?_, hx'_eq, ?_, ?_, ?_⟩
  · cases h2v_cases with
    | inl h1 => omega
    | inr h2 => omega
  · intro he
    rw [hx'_eq]
    exact hpow.1 he
  · intro ho
    rw [hx'_eq]
    exact hpow.2 ho
  · intro hx3
    rw [hstep]
    omega

/-! ### Section 3: Exact Polarity-Dual Triple-Triple Macro-Rail Laws (`M1`, `P1`, `R3`) -/

def T1 (x : Nat) : Nat := (3 * x + 1) / 2
def T2 (x : Nat) : Nat := (3 * x + 1) / 4
def T3 (x : Nat) : Nat := (3 * x + 1) / 8

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => iterNat f m (f x)

private theorem m1_rail_iter :
    ∀ (m q : Nat), 1 ≤ q → iterNat T1 m (q * 2 ^ m - 1) = 3 ^ m * q - 1 := by
  intro m
  induction m with
  | zero =>
    intro q _
    simp [iterNat]
  | succ k ih =>
    intro q hq
    have hstep : T1 (q * 2 ^ (k + 1) - 1) = (3 * q) * 2 ^ k - 1 := by
      unfold T1
      have hpos : 1 ≤ q * 2 ^ k := Nat.mul_le_mul hq (pow2_pos k)
      have hpow : q * 2 ^ (k + 1) = 2 * (q * 2 ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_left_comm]
      have h3q : 3 * q * 2 ^ k = 3 * (q * 2 ^ k) := Nat.mul_assoc 3 q (2 ^ k)
      have hnum : 3 * (q * 2 ^ (k + 1) - 1) + 1 = 2 * (3 * q * 2 ^ k - 1) := by
        rw [hpow, h3q]
        omega
      rw [hnum, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    change iterNat T1 k (T1 (q * 2 ^ (k + 1) - 1)) = 3 ^ (k + 1) * q - 1
    rw [hstep, ih (3 * q) (by omega), Nat.pow_succ]
    have hcoef : 3 ^ k * (3 * q) = 3 ^ k * 3 * q := (Nat.mul_assoc (3 ^ k) 3 q).symm
    rw [hcoef]

private theorem p1_rail_iter :
    ∀ (m q r : Nat), iterNat T2 m (q * 2 ^ (2 * m + r + 1) + 1) = 3 ^ m * q * 2 ^ (r + 1) + 1 := by
  intro m
  induction m with
  | zero =>
    intro q r
    simp [iterNat]
  | succ k ih =>
    intro q r
    have hstep : T2 (q * 2 ^ (2 * (k + 1) + r + 1) + 1) = (3 * q) * 2 ^ (2 * k + r + 1) + 1 := by
      unfold T2
      have hexp : 2 * (k + 1) + r + 1 = (2 * k + r + 1) + 2 := by omega
      have hpow : q * 2 ^ (2 * (k + 1) + r + 1) = 4 * (q * 2 ^ (2 * k + r + 1)) := by
        rw [hexp, Nat.pow_add]
        have h4 : 2 ^ 2 = 4 := rfl
        rw [h4, Nat.mul_comm (2 ^ (2 * k + r + 1)) 4, Nat.mul_left_comm]
      have h3q : 3 * q * 2 ^ (2 * k + r + 1) = 3 * (q * 2 ^ (2 * k + r + 1)) :=
        Nat.mul_assoc 3 q _
      have hnum : 3 * (q * 2 ^ (2 * (k + 1) + r + 1) + 1) + 1 =
                  4 * ((3 * q) * 2 ^ (2 * k + r + 1) + 1) := by
        rw [hpow, h3q]
        omega
      rw [hnum, Nat.mul_div_cancel_left _ (by omega : 0 < 4)]
    change iterNat T2 k (T2 (q * 2 ^ (2 * (k + 1) + r + 1) + 1)) = 3 ^ (k + 1) * q * 2 ^ (r + 1) + 1
    rw [hstep, ih (3 * q) r, Nat.pow_succ 3 k]
    have hcoef : 3 ^ k * (3 * q) = 3 ^ k * 3 * q := (Nat.mul_assoc (3 ^ k) 3 q).symm
    rw [hcoef]

private theorem r3_single_step
    (x w u : Nat) (hw : 4 ≤ w) (hx : 5 * x = 2 ^ w * u + 1) :
    (3 * x + 1) % 8 = 0 ∧
    T3 x % 2 = 1 ∧
    5 * T3 x = 2 ^ (w - 3) * (3 * u) + 1 := by
  have hpow3 : 2 ^ w = 8 * 2 ^ (w - 3) := by
    have hsplit : w = 3 + (w - 3) := by omega
    conv => lhs; rw [hsplit]
    rw [Nat.pow_add]
  have h5id : 5 * (3 * x + 1) = 3 * (2 ^ w * u) + 8 := by omega
  have h5mul8 : 5 * (3 * x + 1) = 8 * (3 * (2 ^ (w - 3) * u) + 1) := by
    rw [h5id, hpow3]
    have h1 : 8 * 2 ^ (w - 3) * u = 8 * (2 ^ (w - 3) * u) := Nat.mul_assoc 8 _ u
    rw [h1]
    omega
  have h5mod8 : (5 * (3 * x + 1)) % 8 = 0 := by
    rw [h5mul8]
    omega
  have hdiv8 : (3 * x + 1) % 8 = 0 := by omega
  have hT3 : 8 * T3 x = 3 * x + 1 := by
    unfold T3
    have := Nat.div_add_mod (3 * x + 1) 8
    omega
  have h5T3 : 5 * T3 x = 2 ^ (w - 3) * (3 * u) + 1 := by
    have h8eq : 8 * (5 * T3 x) = 8 * (2 ^ (w - 3) * (3 * u) + 1) := by
      have hl : 8 * (5 * T3 x) = 5 * (8 * T3 x) := Nat.mul_left_comm _ _ _
      have hr : 3 * (2 ^ (w - 3) * u) = 2 ^ (w - 3) * (3 * u) := (Nat.mul_left_comm _ 3 u).symm
      rw [hl, hT3, h5mul8, hr]
    omega
  have hodd : T3 x % 2 = 1 := by
    have h2div : 2 ^ (w - 3) % 2 = 0 := by
      have hs : w - 3 = (w - 4) + 1 := by omega
      rw [hs, Nat.pow_succ]
      omega
    have h5mod2 : (5 * T3 x) % 2 = 1 := by
      rw [h5T3, Nat.add_mod, Nat.mul_mod, h2div, Nat.zero_mul]
    omega
  exact ⟨hdiv8, hodd, h5T3⟩

private theorem r3_rail_iter :
    ∀ (m x w u : Nat), 3 * m < w → u % 2 = 1 → 5 * x = 2 ^ w * u + 1 →
      5 * iterNat T3 m x = 2 ^ (w - 3 * m) * (3 ^ m * u) + 1 := by
  intro m
  induction m with
  | zero =>
    intro x w u _ _ hx
    simpa [iterNat] using hx
  | succ k ih =>
    intro x w u hlt hu hx
    have hw4 : 4 ≤ w := by omega
    have h1 := r3_single_step x w u hw4 hx
    have hu' : (3 * u) % 2 = 1 := by omega
    have hlt' : 3 * k < w - 3 := by omega
    have hrec := ih (T3 x) (w - 3) (3 * u) hlt' hu' h1.2.2
    change 5 * iterNat T3 k (T3 x) = 2 ^ (w - 3 * (k + 1)) * (3 ^ (k + 1) * u) + 1
    have hsub : w - 3 - 3 * k = w - 3 * (k + 1) := by omega
    have hcoef : 3 ^ k * (3 * u) = 3 ^ (k + 1) * u := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hsub, hcoef] at hrec
    exact hrec

/-- **Theorem 3: Exact Polarity-Dual Triple-Triple Macro-Rail Law (`M1`, `P1`, `R3`).**
    Unifies the exact closed-form jumps on all three 2-adic fixed-point rails:
    `-1` inverse triple-triple (`"1"^m`), `+1` forward triple-triple (`"0"^{2m}`),
    and `1/5` `Log 1-2-3` period-4 rail (`"0011"`, via `5(3x+1) = 3(5x-1) + 8`). -/
theorem polarity_dual_triple_triple_macro_rails_law :
    (∀ m q : Nat, 1 ≤ q → iterNat T1 m (q * 2 ^ m - 1) = 3 ^ m * q - 1) ∧
    (∀ m q r : Nat, iterNat T2 m (q * 2 ^ (2 * m + r + 1) + 1) = 3 ^ m * q * 2 ^ (r + 1) + 1) ∧
    (∀ x : Nat, 1 ≤ x → 5 * (3 * x + 1) = 3 * (5 * x - 1) + 8) ∧
    (∀ m x w u : Nat, 3 * m < w → u % 2 = 1 → 5 * x = 2 ^ w * u + 1 →
      5 * iterNat T3 m x = 2 ^ (w - 3 * m) * (3 ^ m * u) + 1) := by
  refine ⟨m1_rail_iter, p1_rail_iter, ?_, r3_rail_iter⟩
  intro x hx
  omega

#print axioms TriCompletionContainerAndPolarityRail.two_sided_parent_container_law
#print axioms TriCompletionContainerAndPolarityRail.three_adic_octave_flip_and_mod9_pf_exclusion_law
#print axioms TriCompletionContainerAndPolarityRail.polarity_dual_triple_triple_macro_rails_law

end TriCompletionContainerAndPolarityRail
