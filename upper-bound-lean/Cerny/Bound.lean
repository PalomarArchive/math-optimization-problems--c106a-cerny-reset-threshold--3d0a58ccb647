module
public import Mathlib

@[expose] public section

/-!
# Explicit positive gap exponent for the asymptotic Černý upper bound

We define an explicitly defined natural-number exponent `c0Exp` such that
`limsup Rmax(n) / n³ ≤ 1/8 - 1 / 2 ^ c0Exp`.
All auxiliary bounds are pure dyadic powers `1 / 2 ^ k`, keeping the entire
quantitative parameter ladder elementary and free of ultrafilters or compactness.
-/

namespace Cerny

/-- Gap exponent `kgExp kη` used outside the near-`1/2` strip (in `integral_gc_lt_gap` and `integral_gc_mid_gap`). -/
def kgExp (kη : ℕ) : ℕ := max (kη + 13) 18

/-- Step-bound tolerance exponent `ε = 1 / 2 ^ (kεExp kη)`. -/
def kεExp (kη : ℕ) : ℕ := kgExp kη + 6

/-- Case-A `ε₀` exponent (handles both `2s ≥ 1 - c` and the near-threshold strip). -/
def kε0Exp (kη : ℕ) : ℕ := kεExp kη + 5

/-- Spectral-classes `ξ` exponent (`ξ = ε₀² / 16`). -/
def kξExp (kη : ℕ) : ℕ := 2 * kε0Exp kη + 4

/-- Upper-bound exponent `kK` such that `spectral_classes` yields `K ≤ 2 ^ kK`. -/
def kKExp (kη : ℕ) : ℕ := (kξExp kη + 3) * 2 ^ (2 * kξExp kη + 2)

/-- Slow-degree error exponent `η_deg` sufficient for both Case A (incl. strip) and Case B. -/
def kηAExp (kη : ℕ) : ℕ := kKExp kη + kεExp kη + 11

/-- Required `e / n ≤ 1 / 2 ^ (keExp kη)`. -/
def keExp (kη : ℕ) : ℕ := 2 * kηAExp kη + 7

/-- Required `2^J * J * B / n² ≤ 1 / 2 ^ (kJBExp kη)`. -/
def kJBExp (kη : ℕ) : ℕ := kηAExp kη + kεExp kη + 11

/-- Required `B / n² ≤ 1 / 2 ^ (kMExp kη)` and `X = n² / (L0 + P) ≥ 2 ^ (2 * kMExp kη + 3)`. -/
def kMExp (kη : ℕ) : ℕ :=
  max (2 ^ keExp kη + 2) (4 * max (kJBExp kη) (2 ^ (2 * kηAExp kη + 9)) + 4)

/-- Required `t / n² ≤ 1 / 2 ^ (kPsi kη)` in the quantitative Section 2.1 ladder. -/
def kPsi (kη : ℕ) : ℕ := 2 * kMExp kη + 4

/-- Spectral-classes exponent for the fixed near-`1/2` check (`ε_A = 1/32, ε0_A = 1/512, ξ = 1/2^22`). -/
def kKHalf : ℕ := (22 + 3) * 2 ^ (2 * 22 + 2)

lemma kKHalf_ge : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kKHalf := le_rfl

/-- Fixed near-`1/2` window exponent (`η_h = 1 / 2 ^ kηHalf`, so `2 ^ kKHalf * η_h = 1 / 1024`). -/
def kηHalf : ℕ := kKHalf + 10

/-- Parametric 9-step dyadic time-scale ladder (`b_i = 1 / 2 ^ (bExpFrom k0 i)`). -/
def bExpFrom (k0 : ℕ) : ℕ → ℕ
  | 0 => k0 + 30
  | i + 1 => max (2 * bExpFrom k0 i + 9) (kPsi (bExpFrom k0 i + 8))

/-- Parametric explicit gap exponent. -/
def c0ExpFrom (k0 : ℕ) : ℕ := kgExp (bExpFrom k0 8 + 8) + 3

/-- Parametric explicit positive gap. -/
noncomputable def c0From (k0 : ℕ) : ℝ := 1 / (2 : ℝ) ^ c0ExpFrom k0

/-- The 9-step dyadic time-scale ladder instantiated at `k0 = kKHalf`. -/
def bExp (i : ℕ) : ℕ := bExpFrom kKHalf i

/-- Explicit exponent for the final gap `c0 = 1 / 2 ^ c0Exp`. -/
def c0Exp : ℕ := c0ExpFrom kKHalf

/-- The explicit positive gap `c0 = 1 / 2 ^ c0Exp`. -/
noncomputable def c0 : ℝ := c0From kKHalf

lemma bExp_zero_eq : bExp 0 = kηHalf + 20 := by
  change kKHalf + 30 = (kKHalf + 10) + 20
  omega

lemma bExp_succ_eq (i : ℕ) : bExp (i + 1) = max (2 * bExp i + 9) (kPsi (bExp i + 8)) := rfl

lemma two_mul_bExp_add9_le_succ (i : ℕ) : 2 * bExp i + 9 ≤ bExp (i + 1) :=
  le_max_left (2 * bExp i + 9) (kPsi (bExp i + 8))

lemma c0_eq : c0 = 1 / (2 : ℝ) ^ c0Exp := rfl

lemma c0_pos : 0 < c0 := by
  unfold c0 c0From; positivity

lemma c0From_lt_eighth (k0 : ℕ) : c0From k0 < 1 / 8 := by
  have h : 3 < c0ExpFrom k0 := by unfold c0ExpFrom kgExp; omega
  have h8 : (8 : ℝ) < (2 : ℝ) ^ c0ExpFrom k0 :=
    lt_of_eq_of_lt (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3) (pow_lt_pow_right₀ (by norm_num) h)
  exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 8) h8

lemma c0_lt_eighth : c0 < 1 / 8 := c0From_lt_eighth kKHalf

lemma two_mul_c0From_le_inv_256 (k0 : ℕ) : 2 * c0From k0 ≤ 1 / 256 := by
  unfold c0From c0ExpFrom
  have e : 2 * ((1 : ℝ) / (2 : ℝ) ^ (kgExp (bExpFrom k0 8 + 8) + 3)) =
      1 / (2 : ℝ) ^ (kgExp (bExpFrom k0 8 + 8) + 2) := by
    rw [show kgExp (bExpFrom k0 8 + 8) + 3 = (kgExp (bExpFrom k0 8 + 8) + 2) + 1 by omega, pow_succ]
    ring
  rw [e]
  have h8 : 8 ≤ kgExp (bExpFrom k0 8 + 8) + 2 := by unfold kgExp; omega
  simpa [show (2 : ℝ) ^ 8 = 256 by norm_num] using
    one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ 8)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h8)

lemma two_mul_c0_le_inv_256 : 2 * c0 ≤ 1 / 256 := two_mul_c0From_le_inv_256 kKHalf

lemma bExpFrom_le_succ (k0 i : ℕ) : bExpFrom k0 i ≤ bExpFrom k0 (i + 1) := by
  show bExpFrom k0 i ≤ max (2 * bExpFrom k0 i + 9) (kPsi (bExpFrom k0 i + 8))
  exact le_trans (by omega : bExpFrom k0 i ≤ 2 * bExpFrom k0 i + 9) (le_max_left _ _)

lemma bExpFrom_mono (k0 : ℕ) {i j : ℕ} (h : i ≤ j) : bExpFrom k0 i ≤ bExpFrom k0 j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (bExpFrom_le_succ k0 j)

lemma bExp_le_succ (i : ℕ) : bExp i ≤ bExp (i + 1) := bExpFrom_le_succ kKHalf i

lemma bExp_mono {i j : ℕ} (h : i ≤ j) : bExp i ≤ bExp j := bExpFrom_mono kKHalf h

lemma eight_le_bExpFrom (k0 i : ℕ) : 8 ≤ bExpFrom k0 i :=
  le_trans (by show 8 ≤ k0 + 30; omega) (bExpFrom_mono k0 (Nat.zero_le i))

lemma eight_le_bExp (i : ℕ) : 8 ≤ bExp i := eight_le_bExpFrom kKHalf i

lemma kηHalf_le_bExpFrom (k0 i : ℕ) : k0 + 10 ≤ bExpFrom k0 i :=
  le_trans (by show k0 + 10 ≤ k0 + 30; omega) (bExpFrom_mono k0 (Nat.zero_le i))

lemma kηHalf_le_bExp (i : ℕ) : kηHalf ≤ bExp i := kηHalf_le_bExpFrom kKHalf i

lemma two_mul_c0From_le (k0 i : ℕ) (hi : i ≤ 8) :
    2 * c0From k0 ≤ 1 / (2 : ℝ) ^ (kgExp (bExpFrom k0 i + 8) + 1) := by
  unfold c0From c0ExpFrom
  have e : 2 * ((1 : ℝ) / (2 : ℝ) ^ (kgExp (bExpFrom k0 8 + 8) + 3)) =
      1 / (2 : ℝ) ^ (kgExp (bExpFrom k0 8 + 8) + 2) := by
    rw [show kgExp (bExpFrom k0 8 + 8) + 3 = (kgExp (bExpFrom k0 8 + 8) + 2) + 1 by omega, pow_succ]
    ring
  rw [e]
  have hm : bExpFrom k0 i ≤ bExpFrom k0 8 := bExpFrom_mono k0 hi
  have hle : kgExp (bExpFrom k0 i + 8) + 1 ≤ kgExp (bExpFrom k0 8 + 8) + 2 := by
    unfold kgExp; omega
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hle)

lemma two_mul_c0_le (i : ℕ) (hi : i ≤ 8) :
    2 * c0 ≤ 1 / (2 : ℝ) ^ (kgExp (bExp i + 8) + 1) := two_mul_c0From_le kKHalf i hi

lemma inv_pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma kgExp_mono {a b : ℕ} (h : a ≤ b) : kgExp a ≤ kgExp b := by unfold kgExp; omega
lemma kεExp_mono {a b : ℕ} (h : a ≤ b) : kεExp a ≤ kεExp b := by unfold kεExp; have := kgExp_mono h; omega
lemma kε0Exp_mono {a b : ℕ} (h : a ≤ b) : kε0Exp a ≤ kε0Exp b := by unfold kε0Exp; have := kεExp_mono h; omega
lemma kξExp_mono {a b : ℕ} (h : a ≤ b) : kξExp a ≤ kξExp b := by unfold kξExp; have := kε0Exp_mono h; omega

lemma kKExp_mono {a b : ℕ} (h : a ≤ b) : kKExp a ≤ kKExp b := by
  unfold kKExp
  have h1 := kξExp_mono h
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma kηAExp_mono {a b : ℕ} (h : a ≤ b) : kηAExp a ≤ kηAExp b := by
  unfold kηAExp; have := kKExp_mono h; have := kεExp_mono h; omega

lemma keExp_mono {a b : ℕ} (h : a ≤ b) : keExp a ≤ keExp b := by
  unfold keExp; have := kηAExp_mono h; omega

lemma kJBExp_mono {a b : ℕ} (h : a ≤ b) : kJBExp a ≤ kJBExp b := by
  unfold kJBExp; have := kηAExp_mono h; have := kεExp_mono h; omega

lemma kMExp_mono {a b : ℕ} (h : a ≤ b) : kMExp a ≤ kMExp b := by
  unfold kMExp
  have h1 := keExp_mono h
  have h2 := kJBExp_mono h
  have h3 := kηAExp_mono h
  apply max_le
  · exact le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) h1) 2) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hm : max (kJBExp a) (2 ^ (2 * kηAExp a + 9)) ≤ max (kJBExp b) (2 ^ (2 * kηAExp b + 9)) :=
      max_le_max h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

lemma kεExp_ge (k : ℕ) : k + 19 ≤ kεExp k := by unfold kεExp kgExp; omega
lemma kηAExp_ge_kε (k : ℕ) : kεExp k + 11 ≤ kηAExp k := by unfold kηAExp; omega
lemma kηAExp_ge (k : ℕ) : k ≤ kηAExp k := by have := kεExp_ge k; have := kηAExp_ge_kε k; omega
lemma keExp_ge_kηA (k : ℕ) : kηAExp k ≤ keExp k := by unfold keExp; omega
lemma kKExp_ge (k : ℕ) : k ≤ kKExp k := by
  unfold kKExp kξExp kε0Exp kεExp kgExp
  have h1 : 1 ≤ 2 ^ (2 * (2 * (max (k + 13) 18 + 6 + 5) + 4) + 2) := Nat.one_le_pow _ _ (by norm_num)
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

lemma six_le_kMExp (k : ℕ) : 6 ≤ kMExp k := by
  unfold kMExp
  have h1 : 6 ≤ 2 ^ (2 * kηAExp k + 9) :=
    le_trans (by norm_num : 6 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ (2 * kηAExp k + 9) ≤ max (kJBExp k) (2 ^ (2 * kηAExp k + 9)) := le_max_right _ _
  exact le_trans (by omega : 6 ≤ 4 * max (kJBExp k) (2 ^ (2 * kηAExp k + 9)) + 4) (le_max_right _ _)

lemma kηAExp_add10_le_kPsi (k : ℕ) : kηAExp k + 10 ≤ kPsi k := by
  have h1 : 2 * kηAExp k + 9 ≤ 2 ^ (2 * kηAExp k + 9) := Nat.lt_two_pow_self.le
  have h2 : 2 ^ (2 * kηAExp k + 9) ≤ kMExp k := by
    unfold kMExp
    have hm : 2 ^ (2 * kηAExp k + 9) ≤ max (kJBExp k) (2 ^ (2 * kηAExp k + 9)) := le_max_right _ _
    exact le_trans (by omega : _ ≤ 4 * max (kJBExp k) (2 ^ (2 * kηAExp k + 9)) + 4) (le_max_right _ _)
  unfold kPsi; omega

lemma kεExp_add3_le_kMExp (k : ℕ) : kεExp k + 3 ≤ kMExp k := by
  have h1 : kJBExp k ≤ kMExp k := by
    unfold kMExp
    exact le_trans (by omega : _ ≤ 4 * max (kJBExp k) (2 ^ (2 * kηAExp k + 9)) + 4) (le_max_right _ _)
  unfold kJBExp at h1; omega

lemma kKExp_le_kPsi (k : ℕ) : kKExp k ≤ kPsi k := by
  have h1 : kKExp k ≤ kηAExp k := by unfold kηAExp; omega
  have h2 := kηAExp_add10_le_kPsi k
  omega

lemma kεExp_le_kMExp (k : ℕ) : kεExp k ≤ kMExp k := by
  have := kεExp_add3_le_kMExp k; omega

lemma kηAExp_add10_le_kMExp (k : ℕ) : kηAExp k + 10 ≤ kMExp k := by
  have h1 : kηAExp k ≤ 2 ^ (2 * kηAExp k + 9) := le_trans (by omega) Nat.lt_two_pow_self.le
  have h2 : 2 ^ (2 * kηAExp k + 9) ≤ 4 * max (kJBExp k) (2 ^ (2 * kηAExp k + 9)) + 4 := by
    have := le_max_right (kJBExp k) (2 ^ (2 * kηAExp k + 9)); omega
  have h3 : 4 * max (kJBExp k) (2 ^ (2 * kηAExp k + 9)) + 4 ≤ kMExp k := le_max_right _ _
  have h4 : 2 * kηAExp k + 9 ≤ 2 ^ (2 * kηAExp k + 9) := Nat.lt_two_pow_self.le
  omega

end Cerny
