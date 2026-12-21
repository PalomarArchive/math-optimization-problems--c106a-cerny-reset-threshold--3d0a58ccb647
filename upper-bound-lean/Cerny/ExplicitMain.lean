module
public import Cerny.ExplicitCore
public import Cerny.General

@[expose] public section

/-!
# Explicit asymptotic Černý upper bound: `limsup Rmax(n) / n³ ≤ 1/8 - c₀`

Modifications (Apache-2.0 §4(b)):
- Replaces the ultrafilter/compactness layers (`Final18.lean`, `Half.lean`, `Main18.lean`)
  with a fully finitary proof parameterized by `Cerny.c0 = 1 / 2 ^ c0Exp > 0`.
- Reuses `first_half` (`FirstHalf.lean`), `integral_gc_eq` (`Calc18.lean`), and `reduce_sc`
  (`General.lean`).
- Retains `limsup_Rmax_lt` as an immediate corollary of `limsup_Rmax_le_explicit`.
-/

open Filter Finset

namespace Cerny

universe u

section ExplicitFinal

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

private lemma pow_two_cast_le {k n : ℕ} (h : 2 ^ k ≤ n) : (2 : ℝ) ^ k ≤ (n : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using Nat.cast_le (α := ℝ).mpr h

private lemma lamC_le_explicit (Su : Setup δ) : lam δ (Fintype.card Q - Su.m) ≤ Su.L := by
  have h : Fintype.card Q - Su.m ≤ defi δ Su.v := by
    have := card_img_add_defi (δ := δ) Su.v
    have : Su.m = (img δ univ Su.v).card := rfl
    omega
  exact (lam_le h).trans Su.hv

private lemma Cdef_le_explicit [Nonempty Q] (Su : Setup δ) :
    Fintype.card Q - Su.m ≤ Fintype.card Q - 1 := by
  have hpos : 0 < Su.m := card_pos.2 Su.R_nonempty
  omega

end ExplicitFinal

section ParametricExplicit

variable (kK0 : ℕ)
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- Quantitative lower bound on `1/8 - ∫_0^{1-c} g_c` on `[1/2^kη, 1/3 - 1/1000] ∪ [1/2 + η_h/32, 1]`. -/
lemma integral_gc_lt_gap {kη : ℕ} {c : ℝ} (hkh : (kK0 + 10) ≤ kη)
    (hc : (1 / (2 : ℝ) ^ kη ≤ c ∧ c ≤ 1 / 3 - 1 / 1000) ∨
      (1 / 2 + 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) ≤ c ∧ c ≤ 1)) :
    1 / (2 : ℝ) ^ kgExp kη ≤ 1 / 8 - ∫ s in (0 : ℝ)..(1 - c), gc c s := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc0 : 0 ≤ c := le_trans (by positivity) h1
    have hc1 : c ≤ 1 := by linarith
    rw [integral_gc_eq hc0 hc1 (by linarith), max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 2 * c)]
    have hprod : 1 / (2 : ℝ) ^ (kη + 13) ≤ c * (1 - 2 * c) * (1 - 3 * c) / 8 := by
      have ha : (1 : ℝ) / 3 ≤ 1 - 2 * c := by linarith
      have hb : (3 : ℝ) / 1000 ≤ 1 - 3 * c := by linarith
      have hmul : (1 / (2 : ℝ) ^ kη) * (1 / 3) * (3 / 1000) / 8 ≤ c * (1 - 2 * c) * (1 - 3 * c) / 8 := by
        have h12 : (1 / (2 : ℝ) ^ kη) * (1 / 3) ≤ c * (1 - 2 * c) :=
          mul_le_mul h1 ha (by norm_num) hc0
        have h123 : (1 / (2 : ℝ) ^ kη) * (1 / 3) * (3 / 1000) ≤ c * (1 - 2 * c) * (1 - 3 * c) :=
          mul_le_mul h12 hb (by norm_num) (by positivity)
        linarith
      have heq : (1 / (2 : ℝ) ^ kη) * (1 / 3) * (3 / 1000) / 8 = 1 / ((2 : ℝ) ^ kη * 8000) := by ring
      have hle : (1 : ℝ) / (2 : ℝ) ^ (kη + 13) ≤ 1 / ((2 : ℝ) ^ kη * 8000) := by
        rw [pow_add]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ kη by positivity])
      linarith
    have hkg : 1 / (2 : ℝ) ^ kgExp kη ≤ 1 / (2 : ℝ) ^ (kη + 13) := inv_pow_le (by unfold kgExp; omega)
    nlinarith
  · have hp5 : (0 : ℝ) < 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) := by positivity
    have hc0 : 0 ≤ c := by linarith only [h1, hp5]
    have hc1 : c ≤ 1 := h2
    have h12c : 1 - 2 * c ≤ 0 := by linarith only [h1, hp5]
    rw [integral_gc_eq hc0 hc1 (by linarith only [h2]), max_eq_right h12c]
    have hprod : 1 / (2 : ℝ) ^ ((kK0 + 10) + 9) ≤ c ^ 2 * (2 * c - 1) / 8 := by
      have hc_half : (1 : ℝ) / 2 ≤ c := by linarith only [h1, hp5]
      have ha : (1 : ℝ) / 4 ≤ c ^ 2 := by nlinarith only [hc_half]
      have hb : 1 / (2 : ℝ) ^ ((kK0 + 10) + 4) ≤ 2 * c - 1 := by
        have : 2 * (1 / (2 : ℝ) ^ ((kK0 + 10) + 5)) = 1 / (2 : ℝ) ^ ((kK0 + 10) + 4) := by rw [pow_succ]; ring
        linarith only [h1, this]
      have hmul : (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ ((kK0 + 10) + 4)) / 8 ≤ c ^ 2 * (2 * c - 1) / 8 := by
        have := mul_le_mul ha hb (by positivity) (sq_nonneg c)
        linarith only [this]
      have heq : (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ ((kK0 + 10) + 4)) / 8 = 1 / (2 : ℝ) ^ ((kK0 + 10) + 9) := by
        rw [show (kK0 + 10) + 9 = ((kK0 + 10) + 4) + 5 by omega, pow_add]; norm_num; ring
      linarith only [hmul, heq]
    have hkg : 1 / (2 : ℝ) ^ kgExp kη ≤ 1 / (2 : ℝ) ^ ((kK0 + 10) + 9) := inv_pow_le (by unfold kgExp; omega)
    linarith only [hprod, hkg]

/-- Quantitative lower bound on `1/8 - ((1/2 - c)²/4 + ∫_0^{1/2} g_c)` on `[1/3 - 1/1000, 1/2 - η_h/32]`. -/
lemma integral_gc_mid_gap {kη : ℕ} {c : ℝ} (hkh : (kK0 + 10) ≤ kη)
    (h1 : 1 / 3 - 1 / 1000 ≤ c) (h2 : c ≤ 1 / 2 - 1 / (2 : ℝ) ^ ((kK0 + 10) + 5)) :
    1 / (2 : ℝ) ^ kgExp kη ≤ 1 / 8 - ((1 / 2 - c) ^ 2 / 4 + ∫ s in (0 : ℝ)..(1 / 2), gc c s) := by
  have hp5 : (0 : ℝ) < 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) := by positivity
  have hc0 : 0 ≤ c := by linarith only [h1]
  have hc1 : c ≤ 1 := by linarith only [h2, hp5]
  have h12c : 0 ≤ 1 - 2 * c := by linarith only [h2, hp5]
  have hhc : (1 - c) / 2 ≤ 1 / 2 := by linarith only [hc0]
  rw [integral_gc_eq hc0 hc1 hhc, max_eq_left h12c]
  have hc_hi : c ≤ 1 / 2 := by linarith only [h2, hp5]
  have hq : (1 : ℝ) / 20 ≤ -c ^ 2 + 2 * c - 1 / 2 := by nlinarith only [h1, hc_hi]
  have hd : 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) ≤ 1 / 2 - c := by linarith only [h2]
  have hd0 : 0 ≤ 1 / 2 - c := by linarith only [h2, hp5]
  have hprod : 1 / (2 : ℝ) ^ ((kK0 + 10) + 12) ≤ (1 / 2 - c) * (-c ^ 2 + 2 * c - 1 / 2) / 4 := by
    have hmul : (1 / (2 : ℝ) ^ ((kK0 + 10) + 5)) * (1 / 20) / 4 ≤
        (1 / 2 - c) * (-c ^ 2 + 2 * c - 1 / 2) / 4 := by
      have := mul_le_mul hd hq (by norm_num) hd0
      linarith only [this]
    have hle : (1 : ℝ) / (2 : ℝ) ^ ((kK0 + 10) + 12) ≤ (1 / (2 : ℝ) ^ ((kK0 + 10) + 5)) * (1 / 20) / 4 := by
      rw [show (kK0 + 10) + 12 = ((kK0 + 10) + 5) + 7 by omega, pow_add]
      have hp : (0 : ℝ) < (2 : ℝ) ^ ((kK0 + 10) + 5) := by positivity
      calc 1 / ((2 : ℝ) ^ ((kK0 + 10) + 5) * 2 ^ 7) ≤ 1 / ((2 : ℝ) ^ ((kK0 + 10) + 5) * 80) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith only [hp])
        _ = (1 / (2 : ℝ) ^ ((kK0 + 10) + 5)) * (1 / 20) / 4 := by ring
    linarith only [hmul, hle]
  have hkg : 1 / (2 : ℝ) ^ kgExp kη ≤ 1 / (2 : ℝ) ^ ((kK0 + 10) + 12) := inv_pow_le (by unfold kgExp; omega)
  have halg : 1 / 8 - ((1 / 2 - c) ^ 2 / 4 +
      ((1 - c ^ 2) / 8 - c * (1 - 2 * c) ^ 2 / 8 + (1 / 2 - (1 - c) / 2) * (c ^ 2 / 2))) =
      (1 / 2 - c) * (-c ^ 2 + 2 * c - 1 / 2) / 4 := by ring
  rw [halg]
  linarith only [hprod, hkg]

/-- Quantitative upper bound on `∫_0^{1-c} g_c` near `c = 1/2`. -/
lemma integral_gc_near_half (hkK0 : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kK0) {c : ℝ}
    (h1 : 1 / 2 - 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) ≤ c)
    (h2 : c ≤ 1 / 2 + 1 / (2 : ℝ) ^ ((kK0 + 10) + 5)) :
    ∫ s in (0 : ℝ)..(1 - c), gc c s ≤ 1 / 8 + 1 / (2 : ℝ) ^ ((kK0 + 10) + 9) := by
  set ηh : ℝ := 1 / (2 : ℝ) ^ (kK0 + 10)
  have hηh_pos : 0 < ηh := by positivity
  have hηh_le : ηh ≤ 1 / 16 := by
    have h := inv_pow_le (a := 4) (b := (kK0 + 10)) (by have h1 : 20 ≤ kK0 := le_trans (by norm_num : 20 ≤ (22 + 3) * 1) (le_trans (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))) hkK0); omega)
    simpa only [ηh, one_div, show (2 : ℝ) ^ 4 = 16 by norm_num] using h
  have hq : 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) = ηh / 32 := by simp only [ηh]; rw [pow_add]; norm_num; ring
  have h512 : 1 / (2 : ℝ) ^ ((kK0 + 10) + 9) = ηh / 512 := by simp only [ηh]; rw [pow_add]; norm_num; ring
  rw [hq] at h1 h2; rw [h512]
  have hc0 : 0 ≤ c := by linarith only [h1, hηh_le]
  have hc1 : c ≤ 1 := by linarith only [h2, hηh_le]
  rw [integral_gc_eq hc0 hc1 (by linarith only [hc1])]
  rcases le_or_gt c (1 / 2) with hle | hgt
  · rw [max_eq_left (by linarith only [hle] : (0 : ℝ) ≤ 1 - 2 * c)]
    have h12 : 1 - 2 * c ≤ ηh / 16 := by linarith only [h1]
    have h31 : 3 * c - 1 ≤ 1 / 2 := by linarith only [hle]
    have h31_0 : 0 ≤ 3 * c - 1 := by linarith only [h1, hηh_le]
    have ha : c * (1 - 2 * c) ≤ (1 / 2) * (ηh / 16) :=
      mul_le_mul hle h12 (by linarith only [hle]) (by norm_num)
    have hprod : c * (1 - 2 * c) * (3 * c - 1) ≤ (1 / 2) * (ηh / 16) * (1 / 2) :=
      mul_le_mul ha h31 h31_0 (by positivity)
    linarith only [hprod]
  · rw [max_eq_right (by linarith only [hgt] : 1 - 2 * c ≤ 0)]
    have : 0 ≤ c ^ 2 * (2 * c - 1) := mul_nonneg (sq_nonneg c) (by linarith only [hgt])
    linarith only [this, hηh_pos]

/-- Explicit bound on `[1/2^kη, 1/3 - 1/1000] ∪ [1/2 + η_h/32, 1]`. -/
theorem contra_I_explicit (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ) (hkh : (kK0 + 10) ≤ kη)
    (hc : (1 / (2 : ℝ) ^ kη ≤ ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q ∧
        ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q ≤ 1 / 3 - 1 / 1000) ∨
      (1 / 2 + 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) ≤ ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q ∧
        ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q ≤ 1))
    (hPbig : (2 : ℝ) ^ kKExp kη * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q) :
    (lam δ (Fintype.card Q - 1) : ℝ) ≤ (1 / 8 - 1 / (2 : ℝ) ^ (kgExp kη + 1)) * (Fintype.card Q : ℝ) ^ 3 := by
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  set C := n - Su.m
  set c : ℝ := (C : ℝ) / N
  set ε : ℝ := 1 / (2 : ℝ) ^ kεExp kη
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos _) hn)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [div_le_one hNpos]; exact Nat.cast_le.mpr (Nat.sub_le n Su.m)
  have hstep := step_unif_explicit hsc hsync Su J kη hPbig he hB hL hP hJ hJB hn
  have hC := Cdef_le_explicit Su
  have hn2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ 1)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by unfold kηAExp; omega)) hn)
  have ht := lam_telescope (δ := δ) hsync hC le_rfl
  have hs := sum_steps' hsync hc0 hc1 (by positivity : 0 ≤ ε) (by positivity : 0 ≤ ε) (a := C) hC hn2 hstep
  have hcast : ((lam δ (n - 1) : ℕ) : ℝ) = (lam δ C : ℝ) +
      ∑ r ∈ Ico C (n - 1), ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) := by
    rw [ht]; push_cast; ring
  have hLC : (lam δ C : ℝ) ≤ Su.L := by exact_mod_cast lamC_le_explicit Su
  have hLε : (Su.L : ℝ) ≤ ε * N ^ 2 :=
    hL.trans (mul_le_mul_of_nonneg_right (inv_pow_le (kεExp_le_kMExp kη)) (sq_nonneg N))
  have hxR : ((n - C : ℕ) : ℝ) / N = 1 - c := by
    rw [Nat.cast_sub (Nat.sub_le n Su.m), sub_div, div_self hNpos.ne']
  have hgap := integral_gc_lt_gap kK0 hkh hc
  have hεg : ε = (1 / (2 : ℝ) ^ kgExp kη) / 64 := by
    simp only [ε, kεExp]; rw [pow_add]; norm_num; ring
  have hεN : 1 ≤ ε * N := by
    have : (2 : ℝ) ^ kεExp kη ≤ N :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by have := kηAExp_ge_kε kη; omega)) (pow_two_cast_le hn)
    simp only [ε]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega : 1 ≤ n)
  have hN23 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have h1 : (Su.L : ℝ) ≤ ε * N ^ 3 := hLε.trans (mul_le_mul_of_nonneg_left hN23 (by positivity))
  have h2 : (ε * N + 1) * N ^ 2 / 2 ≤ ε * N ^ 3 := by nlinarith
  have h3 : (1 / (2 : ℝ) ^ (kgExp kη + 1)) = (1 / (2 : ℝ) ^ kgExp kη) / 2 := by rw [pow_succ]; ring
  rw [hxR] at hs
  have hN3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  nlinarith

/-- Explicit bound on `[1/3 - 1/1000, 1/2 - η_h/32]`. -/
theorem contra_mid_explicit (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ) (hkh : (kK0 + 10) ≤ kη)
    (hc1 : 1 / 3 - 1 / 1000 ≤ ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q)
    (hc2 : ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q ≤ 1 / 2 - 1 / (2 : ℝ) ^ ((kK0 + 10) + 5))
    (hPbig : (2 : ℝ) ^ kKExp kη * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q) :
    (lam δ (Fintype.card Q - 1) : ℝ) ≤ (1 / 8 - 1 / (2 : ℝ) ^ (kgExp kη + 1)) * (Fintype.card Q : ℝ) ^ 3 := by
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  set C := n - Su.m
  set c : ℝ := (C : ℝ) / N
  set ε : ℝ := 1 / (2 : ℝ) ^ kεExp kη
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos _) hn)
  have hc0 : 0 ≤ c := by linarith
  have hc1' : c ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) by positivity]
  have hstep := step_unif_explicit hsc hsync Su J kη hPbig he hB hL hP hJ hJB hn
  set H0 := n / 2
  have hH0n : 2 * H0 ≤ n := Nat.mul_div_le n 2
  have hCH : C ≤ H0 := by
    have : (C : ℝ) < N / 2 := by
      have := mul_le_mul_of_nonneg_right hc2 hNpos.le
      rw [show c * N = (C : ℝ) by simp only [c]; field_simp] at this
      linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) * N by positivity]
    have h2CR : ((2 * C : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    have : 2 * C < n := Nat.cast_lt.mp h2CR
    omega
  have hn4 : 4 ≤ n := le_trans (by norm_num : 4 ≤ 2 ^ 2)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by unfold kηAExp; omega)) hn)
  have hfh := first_half (δ := δ) hsync hCH hH0n hn4
  have hLC : (lam δ C : ℝ) ≤ Su.L := by exact_mod_cast lamC_le_explicit Su
  have hH0le : H0 ≤ n - 1 := by omega
  have ht := lam_telescope (δ := δ) hsync hH0le le_rfl
  have hs := sum_steps' hsync hc0 hc1' (by positivity : 0 ≤ ε) (by positivity : 0 ≤ ε) (a := H0) hH0le
    (by omega) (fun r hr1 hr2 hr3 => hstep r (hCH.trans hr1) hr2 hr3)
  have hcast : ((lam δ (n - 1) : ℕ) : ℝ) = (lam δ H0 : ℝ) +
      ∑ r ∈ Ico H0 (n - 1), ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) := by
    rw [ht]; push_cast; ring
  have hH0R : (H0 : ℝ) ≤ N / 2 := by
    have h2H : ((2 * H0 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hH0n
    push_cast at h2H; linarith only [h2H]
  have hH0R' : N / 2 - 1 ≤ (H0 : ℝ) := by
    have : (n : ℝ) ≤ 2 * H0 + 1 := by exact_mod_cast (show n ≤ 2 * H0 + 1 by omega)
    linarith
  have hεg : ε = (1 / (2 : ℝ) ^ kgExp kη) / 64 := by
    simp only [ε, kεExp]; rw [pow_add]; norm_num; ring
  have hεN : 4 ≤ ε * N := by
    have : (2 : ℝ) ^ (kεExp kη + 2) ≤ N :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by have := kηAExp_ge_kε kη; omega)) (pow_two_cast_le hn)
    rw [pow_add] at this; norm_num at this
    simp only [ε]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hLε : (Su.L : ℝ) ≤ ε * N ^ 2 :=
    hL.trans (mul_le_mul_of_nonneg_right (inv_pow_le (kεExp_le_kMExp kη)) (sq_nonneg N))
  have hxR : ((n - H0 : ℕ) : ℝ) / N = 1 - (H0 : ℝ) / N := by
    rw [Nat.cast_sub (by omega : H0 ≤ n), sub_div, div_self hNpos.ne']
  have hint := integral_gc_close' hc0 hc1' (a := ((n - H0 : ℕ) : ℝ) / N) (b := 1 / 2)
    (by positivity) (by norm_num)
  have hclose : |((n - H0 : ℕ) : ℝ) / N - 1 / 2| ≤ ε := by
    rw [hxR, abs_le]
    have ha : (H0 : ℝ) / N ≤ 1 / 2 := by rw [div_le_iff₀ hNpos]; linarith
    have hb : 1 / 2 - ε ≤ (H0 : ℝ) / N := by rw [le_div_iff₀ hNpos]; linarith
    constructor <;> linarith
  have hint' : ∫ x in (0 : ℝ)..(((n - H0 : ℕ) : ℝ) / N), gc c x ≤
      (∫ x in (0 : ℝ)..(1 / 2), gc c x) + ε / 2 := by linarith
  have hHC0 : 0 ≤ (H0 : ℝ) - C := by linarith [show (C : ℝ) ≤ H0 by exact_mod_cast hCH]
  have hHC : (H0 : ℝ) - C ≤ (1 / 2 - c) * N := by
    rw [show (1 / 2 - c) * N = N / 2 - C by simp only [c]; field_simp]; linarith
  have k1 : N * ((H0 : ℝ) - C) ^ 2 / 4 ≤ N ^ 3 * ((1 / 2 - c) ^ 2 / 4) := by
    have := pow_le_pow_left₀ hHC0 hHC 2
    nlinarith
  have k2 : N ^ 3 * (∫ x in (0 : ℝ)..(((n - H0 : ℕ) : ℝ) / N), gc c x) ≤
      N ^ 3 * ((∫ x in (0 : ℝ)..(1 / 2), gc c x) + ε / 2) :=
    mul_le_mul_of_nonneg_left hint' (by positivity)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega : 1 ≤ n)
  have hN23 : N ^ 2 ≤ N ^ 3 := by nlinarith only [hN1, sq_nonneg N]
  have k3 : (N + 1) * (lam δ C : ℝ) ≤ 2 * ε * N ^ 3 := by
    have h1 : (N + 1) * (lam δ C : ℝ) ≤ (N + 1) * (ε * N ^ 2) :=
      mul_le_mul_of_nonneg_left (hLC.trans hLε) (by positivity)
    have h2 : ε * N ^ 2 ≤ ε * N ^ 3 := mul_le_mul_of_nonneg_left hN23 (by positivity)
    calc (N + 1) * (lam δ C : ℝ) ≤ (N + 1) * (ε * N ^ 2) := h1
      _ = ε * N ^ 3 + ε * N ^ 2 := by ring
      _ ≤ ε * N ^ 3 + ε * N ^ 3 := add_le_add_right h2 _
      _ = 2 * ε * N ^ 3 := by ring
  have k4 : 2 * N ^ 2 ≤ ε / 2 * N ^ 3 := by
    have := mul_le_mul_of_nonneg_right hεN (sq_nonneg N)
    linarith only [this]
  have k5 : (ε * N + 1) * N ^ 2 / 2 ≤ ε * N ^ 3 := by
    have hεN1 : 1 ≤ ε * N := by linarith only [hεN]
    have := mul_le_mul_of_nonneg_right hεN1 (sq_nonneg N)
    linarith only [this]
  have hgap := integral_gc_mid_gap kK0 hkh hc1 hc2
  have hgapN := mul_le_mul_of_nonneg_right hgap (pow_nonneg hNpos.le 3)
  have h3 : (1 / (2 : ℝ) ^ (kgExp kη + 1)) = (1 / (2 : ℝ) ^ kgExp kη) / 2 := by rw [pow_succ]; ring
  have hεgN : ε * N ^ 3 = (1 / (2 : ℝ) ^ kgExp kη) * N ^ 3 / 64 := by rw [hεg]; ring
  have h3N : (1 / (2 : ℝ) ^ (kgExp kη + 1)) * N ^ 3 = (1 / (2 : ℝ) ^ kgExp kη) * N ^ 3 / 2 := by rw [h3]; ring
  have hεn3 : 0 ≤ (1 / (2 : ℝ) ^ kgExp kη) * N ^ 3 := by positivity
  linarith only [hcast, hfh, hs, k1, k2, k3, k4, k5, hgapN, hεgN, h3N, hεn3]

/-- Explicit near-`1/2` bound: closes `|c - 1/2| ≤ 1 / 2 ^ ((kK0 + 10) + 5)` via `caseA_half`
with zero `half_claim` limit argument. -/
theorem contra_half_explicit (hkK0 : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kK0) (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ) (hkh : (kK0 + 10) ≤ kη)
    (hc1 : 1 / 2 - 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) ≤ ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q)
    (hc2 : ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q ≤ 1 / 2 + 1 / (2 : ℝ) ^ ((kK0 + 10) + 5))
    (hPbig : (2 : ℝ) ^ kKExp kη * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q) :
    (lam δ (Fintype.card Q - 1) : ℝ) ≤ (1 / 8 - 1 / (2 : ℝ) ^ (kgExp kη + 1)) * (Fintype.card Q : ℝ) ^ 3 := by
  classical
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  set C := n - Su.m
  set c : ℝ := (C : ℝ) / N
  set ηh : ℝ := 1 / (2 : ℝ) ^ (kK0 + 10)
  set ε : ℝ := 1 / (2 : ℝ) ^ kεExp kη
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos _) hn)
  have hηh_pos : 0 < ηh := by positivity
  have hηh_le : ηh ≤ 1 / (2 : ℝ) ^ 30 := inv_pow_le (by have h1 : 20 ≤ kK0 := le_trans (by norm_num : 20 ≤ (22 + 3) * 1) (le_trans (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))) hkK0); omega)
  have hηh_16 : ηh ≤ 1 / 16 := le_trans hηh_le (by norm_num)
  have hq : 1 / (2 : ℝ) ^ ((kK0 + 10) + 5) = ηh / 32 := by simp only [ηh]; rw [pow_add]; norm_num; ring
  have hc0 : 0 ≤ c := by linarith only [hc1, hq, hηh_16]
  have hc1' : c ≤ 1 := by linarith only [hc2, hq, hηh_16]
  have hstep := step_unif_explicit hsc hsync Su J kη hPbig he hB hL hP hJ hJB hn
  -- Step bound ≤ 3/16 n² on the window `(1/4 - 3*ηh/8) n < n - r < n / 4` via `caseA_half`
  have hPbig_h : (2 : ℝ) ^ kK0 * N < Su.P := by
    have hk : kK0 ≤ kKExp kη := by
      have : kK0 ≤ kη := by omega
      exact this.trans (kKExp_ge kη)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hNpos.le) hPbig
  have hhalf_win : ∀ r : ℕ, C ≤ r → r + 2 ≤ n →
      (1 / 4 - 3 * ηh / 8) * N < ((n - r : ℕ) : ℝ) → ((n - r : ℕ) : ℝ) < N / 4 →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤ (3 / 16 : ℝ) * N ^ 2 := by
    intro r _ hr2 hw1 hw2
    by_contra hgt; push Not at hgt
    obtain ⟨w, hwl, hwd⟩ := lam_spec hsync (show r ≤ n - 1 by omega)
    have hΔpos : lam δ r < lam δ (r + 1) := by
      have : (0 : ℝ) < ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) := lt_of_le_of_lt (by positivity) hgt
      have : 0 < lam δ (r + 1) - lam δ r := Nat.cast_pos.mp this
      omega
    have hd_eq := defi_eq_of_lt hsync (by omega) hΔpos hwl hwd
    set S : Finset Q := img δ univ w
    have hScard : S.card = n - r := by
      have := card_img_add_defi (δ := δ) w; simp only [S]; omega
    have hS_incomp : ∀ u : List α, u.length ≤ ⌊(3 / 16 : ℝ) * N ^ 2⌋₊ → (img δ S u).card = S.card := by
      intro u hu
      apply le_antisymm (card_img_le _ _)
      by_contra hlt; push Not at hlt
      have hle := lam_succ_le hwd (by simpa [S] using hlt)
      have huR : (u.length : ℝ) ≤ (3 / 16 : ℝ) * N ^ 2 :=
        (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
      have hlu : ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤ (u.length : ℝ) :=
        Nat.cast_le.mpr (by omega)
      linarith only [hgt, huR, hlu]
    have hs_lo8 : (1 : ℝ) / 8 ≤ (S.card : ℝ) / N := by
      rw [hScard, le_div_iff₀ hNpos]
      have h18 : (1 / 8 : ℝ) ≤ 1 / 4 - 3 * ηh / 8 := by linarith only [hηh_16]
      exact (mul_le_mul_of_nonneg_right h18 hNpos.le).trans hw1.le
    have hc_hi' : c ≤ 1 / 2 + ηh := by linarith only [hc2, hq, hηh_pos]
    have hs_lo' : 1 - 2 * ((S.card : ℝ) / N) ≤ 1 / 2 + 2 * ηh := by
      have hdiv : 1 / 4 - 3 * ηh / 8 < (S.card : ℝ) / N := by
        rw [hScard, lt_div_iff₀ hNpos]; exact hw1
      linarith only [hdiv, hηh_pos]
    have hstrip' : (Su.m : ℝ) - 2 * (S.card : ℝ) ≤ ηh * N := by
      have hm_eq : (Su.m : ℝ) = N - c * N := by
        simp only [c]; rw [div_mul_cancel₀ _ hNpos.ne', Nat.cast_sub Su.m_le_card]; ring
      have hS_eq : (S.card : ℝ) = ((n - r : ℕ) : ℝ) := by exact_mod_cast hScard
      have hc_lo : (1 / 2 - ηh / 32) * N ≤ c * N :=
        mul_le_mul_of_nonneg_right (by linarith only [hc1, hq]) hNpos.le
      have hηN0 : 0 ≤ ηh * N := mul_nonneg hηh_pos.le hNpos.le
      linarith only [hm_eq, hS_eq, hc_lo, hw1, hηN0]
    have he' := he.trans (mul_le_mul_of_nonneg_right (inv_pow_le (keExp_mono hkh)) hNpos.le)
    have hB' := hB.trans (mul_le_mul_of_nonneg_right (inv_pow_le (kMExp_mono hkh)) (sq_nonneg N))
    have hL' := hL.trans (mul_le_mul_of_nonneg_right (inv_pow_le (kMExp_mono hkh)) (sq_nonneg N))
    have hP' := hP.trans (mul_le_mul_of_nonneg_right (inv_pow_le (kMExp_mono hkh)) (sq_nonneg N))
    have hJ' := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (kηAExp_mono hkh)) 9)) hJ
    have hJB' := hJB.trans (mul_le_mul_of_nonneg_right (inv_pow_le (kJBExp_mono hkh)) (sq_nonneg N))
    have hn' := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (kηAExp_mono hkh) 10)) hn
    exact caseA_half_from kK0 hkK0 hsc hsync Su J S hs_lo8 hc_hi' hs_lo' hstrip' hPbig_h he' hB' hL' hP' hJ' hJB' hn' hS_incomp
  -- Apply `sum_steps_pen'` with penalty `N²/32` on `(1/4 - 3*ηh/8) N < n - r < (1/4 - ηh/8) N`
  have hεη : ε ≤ ηh / 2048 := by
    simp only [ε, ηh]
    calc (1 : ℝ) / 2 ^ kεExp kη ≤ 1 / 2 ^ ((kK0 + 10) + 11) := inv_pow_le (by unfold kεExp kgExp; omega)
      _ = 1 / 2 ^ (kK0 + 10) / 2048 := by rw [pow_add]; norm_num; ring
  let pen : ℕ → ℝ := fun r =>
    if (1 / 4 - 3 * ηh / 8) * N < ((n - r : ℕ) : ℝ) ∧ ((n - r : ℕ) : ℝ) < (1 / 4 - ηh / 8) * N
    then N ^ 2 / 32 else 0
  have hpen0 : ∀ r, 0 ≤ pen r := fun r => by simp only [pen]; split_ifs <;> positivity
  have hpenbad : ∀ r, ((n - r : ℕ) : ℝ) < ε * N → pen r = 0 := by
    intro r hr; simp only [pen]; rw [ite_eq_right]
    rintro ⟨h1, -⟩
    have : ε * N ≤ (1 / 4 - 3 * ηh / 8) * N :=
      mul_le_mul_of_nonneg_right (by linarith only [hεη, hηh_16]) hNpos.le
    linarith only [hr, h1, this]
  have hstep' : ∀ r : ℕ, C ≤ r → r + 2 ≤ n → ε * N ≤ ((n - r : ℕ) : ℝ) →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) + pen r ≤
        (gc c (((n - r : ℕ) : ℝ) / N) + ε) * N ^ 2 := by
    intro r hr1 hr2 hr3
    have h1 := hstep r hr1 hr2 hr3
    simp only [pen]; split_ifs with hw
    · have h2 := hhalf_win r hr1 hr2 hw.1 (by linarith only [hw.2, mul_pos hηh_pos hNpos])
      have hs1 : ((n - r : ℕ) : ℝ) / N < 1 / 4 - ηh / 8 := by rw [div_lt_iff₀ hNpos]; exact hw.2
      have hgc_lo : 1 / 4 - ηh / 8 ≤ gc c (((n - r : ℕ) : ℝ) / N) := by
        have hlt_cut : ((n - r : ℕ) : ℝ) / N < (1 - c) / 2 := by linarith only [hs1, hc2, hq, hηh_pos]
        have h2sc_neg : 2 * (((n - r : ℕ) : ℝ) / N) - c ≤ 0 := by linarith only [hs1, hc1, hq, hηh_pos]
        rw [gc_of_lt hlt_cut]; unfold gl; rw [max_eq_right h2sc_neg]; linarith only [hs1, hηh_pos]
      have hmargin : 3 / 16 + 1 / 32 ≤ 1 / 4 - ηh / 8 := by linarith only [hηh_16]
      have hgcN : (3 / 16 + 1 / 32 : ℝ) * N ^ 2 ≤ (gc c (((n - r : ℕ) : ℝ) / N) + ε) * N ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hmargin, hgc_lo, show 0 ≤ ε by positivity]) (sq_nonneg N)
      linarith only [h2, hgcN]
    · linarith only [h1]
  have hCle := Cdef_le_explicit Su
  have hn2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ 1)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by unfold kηAExp; omega)) hn)
  have hs := sum_steps_pen' hsync hc0 hc1' (by positivity : 0 ≤ ε) (by positivity : 0 ≤ ε)
    (a := C) hCle hn2 pen hpen0 hpenbad hstep'
  -- Window count on `(3/4 + ηh/8) N < r < (3/4 + 3*ηh/8) N`
  set r1 := ⌊(3 / 4 + ηh / 8) * N⌋₊ + 1
  set r2 := ⌈(3 / 4 + 3 * ηh / 8) * N⌉₊
  have hr1R : (r1 : ℝ) ≤ (3 / 4 + ηh / 8) * N + 1 := by
    simp only [r1]; push_cast; linarith only [Nat.floor_le (show (0 : ℝ) ≤ (3 / 4 + ηh / 8) * N by positivity)]
  have hr1R' : (3 / 4 + ηh / 8) * N < (r1 : ℝ) := by
    simp only [r1]; push_cast; exact Nat.lt_floor_add_one _
  have hr2R : (3 / 4 + 3 * ηh / 8) * N ≤ (r2 : ℝ) := Nat.le_ceil _
  have hr2R' : (r2 : ℝ) < (3 / 4 + 3 * ηh / 8) * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hηhN : 1024 ≤ ηh * N := by
    have : ηh * N = N / (2 : ℝ) ^ (kK0 + 10) := by simp only [ηh]; ring
    rw [this, le_div_iff₀ (by positivity)]
    have hk_le : (kK0 + 10) + 10 ≤ kηAExp kη + 10 := Nat.add_le_add_right (le_trans hkh (kηAExp_ge kη)) 10
    calc (1024 : ℝ) * 2 ^ (kK0 + 10) = 2 ^ ((kK0 + 10) + 10) := by rw [pow_add]; norm_num; ring
      _ ≤ 2 ^ (kηAExp kη + 10) := pow_le_pow_right₀ (by norm_num) hk_le
      _ ≤ N := pow_two_cast_le hn
  have hwin : ∀ r ∈ Ico r1 r2, r ∈ Ico C (n - 1) ∧ pen r = N ^ 2 / 32 := by
    intro r hr; rw [mem_Ico] at hr
    have hrR1 : (r1 : ℝ) ≤ r := Nat.cast_le.mpr hr.1
    have hrR2 : (r : ℝ) + 1 ≤ r2 := by
      have h := Nat.cast_le (α := ℝ).mpr hr.2
      push_cast at h; exact h
    have hrmax : (r : ℝ) < (3 / 4 + 3 * ηh / 8) * N := by linarith only [hrR2, hr2R']
    have hrmin : (3 / 4 + ηh / 8) * N < (r : ℝ) := by linarith only [hrR1, hr1R']
    have hrnn : r + 3 ≤ n := Nat.cast_le (α := ℝ).mp (by
      push_cast
      have : (3 / 4 + 3 * ηh / 8) * N + 3 ≤ N := by linarith only [hηhN, mul_le_mul_of_nonneg_right hηh_16 hNpos.le]
      linarith only [hrmax, this])
    have hcast : ((n - r : ℕ) : ℝ) = N - r := by rw [Nat.cast_sub (by omega)]
    have hCr : (C : ℝ) ≤ (r : ℝ) := by
      have : c * N = (C : ℝ) := by simp only [c]; exact div_mul_cancel₀ _ hNpos.ne'
      have hCN : (C : ℝ) ≤ (1 / 2 + ηh / 32) * N := by
        rw [← this]; exact mul_le_mul_of_nonneg_right (by linarith only [hc2, hq]) hNpos.le
      have hmid : (1 / 2 + ηh / 32) * N ≤ (3 / 4 + ηh / 8) * N :=
        mul_le_mul_of_nonneg_right (by linarith only [hηh_pos]) hNpos.le
      linarith only [hCN, hmid, hrmin]
    refine ⟨mem_Ico.2 ⟨Nat.cast_le (α := ℝ).mp hCr, by omega⟩, ?_⟩
    simp only [pen]; rw [ite_eq_left]; rw [hcast]
    constructor <;> linarith only [hrmax, hrmin]
  have hpensum : ((r2 - r1 : ℕ) : ℝ) * (N ^ 2 / 32) ≤ ∑ r ∈ Ico C (n - 1), pen r := by
    calc ((r2 - r1 : ℕ) : ℝ) * (N ^ 2 / 32) = ∑ r ∈ Ico r1 r2, pen r := by
          rw [sum_congr rfl (fun r hr => (hwin r hr).2), sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun r hr => (hwin r hr).1) (fun r _ _ => hpen0 r)
  have hcount : 7 / 32 * ηh * N ≤ ((r2 - r1 : ℕ) : ℝ) := by
    have hleR : (r1 : ℝ) ≤ (r2 : ℝ) := by linarith only [hr1R, hr2R, hηhN]
    have hle : r1 ≤ r2 := Nat.cast_le (α := ℝ).mp hleR
    rw [Nat.cast_sub hle]; linarith only [hr1R, hr2R, hηhN]
  have hpensum' : (7 / 1024 : ℝ) * ηh * N ^ 3 ≤ ∑ r ∈ Ico C (n - 1), pen r := by
    have := mul_le_mul_of_nonneg_right hcount (show 0 ≤ N ^ 2 / 32 by positivity)
    linarith only [this, hpensum]
  have hxR : ((n - C : ℕ) : ℝ) / N = 1 - c := by
    rw [Nat.cast_sub (Nat.sub_le n Su.m), sub_div, div_self hNpos.ne']
  rw [hxR] at hs
  have hint := integral_gc_near_half kK0 hkK0 hc1 hc2
  have h512 : 1 / (2 : ℝ) ^ ((kK0 + 10) + 9) = ηh / 512 := by simp only [ηh]; rw [pow_add]; norm_num; ring
  rw [h512] at hint
  have hintN := mul_le_mul_of_nonneg_right hint (pow_nonneg hNpos.le 3)
  have hLC : (lam δ C : ℝ) ≤ Su.L := Nat.cast_le.mpr (lamC_le_explicit Su)
  have hLε : (Su.L : ℝ) ≤ ε * N ^ 2 :=
    hL.trans (mul_le_mul_of_nonneg_right (inv_pow_le (kεExp_le_kMExp kη)) (sq_nonneg N))
  have ht := lam_telescope (δ := δ) hsync hCle le_rfl
  have hcast2 : ((lam δ (n - 1) : ℕ) : ℝ) = (lam δ C : ℝ) +
      ∑ r ∈ Ico C (n - 1), ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) := by
    rw [ht]; push_cast; ring
  have hεN : 1 ≤ ε * N := by
    have : (2 : ℝ) ^ kεExp kη ≤ N :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by have := kηAExp_ge_kε kη; omega)) (pow_two_cast_le hn)
    simp only [ε]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith only [this]
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega : 1 ≤ n)
  have hN23 : N ^ 2 ≤ N ^ 3 := by nlinarith only [hN1, sq_nonneg N]
  have hkg_le : 1 / (2 : ℝ) ^ (kgExp kη + 1) ≤ ηh / 2048 := by
    simp only [ηh]
    calc (1 : ℝ) / 2 ^ (kgExp kη + 1) ≤ 1 / 2 ^ ((kK0 + 10) + 11) := inv_pow_le (by unfold kgExp; omega)
      _ = 1 / 2 ^ (kK0 + 10) / 2048 := by rw [pow_add]; norm_num; ring
  have hN2_η : N ^ 2 ≤ ηh / 1024 * N ^ 3 := by
    have := mul_le_mul_of_nonneg_right hηhN (sq_nonneg N)
    linarith only [this]
  have hLC3 : (lam δ C : ℝ) ≤ ε * N ^ 3 :=
    hLC.trans (hLε.trans (mul_le_mul_of_nonneg_left hN23 (by positivity)))
  have hε_rem : (ε * N + 1) * N ^ 2 / 2 ≤ ε * N ^ 3 := by
    have := mul_le_mul_of_nonneg_right hεN (sq_nonneg N)
    linarith only [this]
  have hε_bd : 3 * ε * N ^ 3 ≤ (3 / 2048 : ℝ) * ηh * N ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith only [hεη]) (pow_nonneg hNpos.le 3)
  have hkg_bd : (1 / (2 : ℝ) ^ (kgExp kη + 1)) * N ^ 3 ≤ (1 / 2048 : ℝ) * ηh * N ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith only [hkg_le]) (pow_nonneg hNpos.le 3)
  have hηhN3 : 0 ≤ ηh * N ^ 3 := by positivity
  linarith only [hcast2, hs, hpensum', hintN, hLC3, hε_rem, hε_bd, hkg_bd, hN2_η, hηhN3]

private lemma cerny_sc_explicit_core (hkK0 : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kK0)
    (Q : Type) [Fintype Q] [DecidableEq Q] (α : Type u) (δ : Q → α → Q)
    (hsc : StronglyConnected δ) (hsync : Synchronizing δ)
    (hn : 2 ^ (2 * bExpFrom kK0 9 + 4) ≤ Fintype.card Q) :
    ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (1 / 8 - 2 * c0From kK0) * (Fintype.card Q : ℝ) ^ 3 := by
  have hn1 : 1 ≤ Fintype.card Q :=
    le_trans (by generalize 2 * bExpFrom kK0 9 + 4 = e; exact Nat.one_le_pow e 2 (by norm_num)) hn
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  have hN3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  obtain ⟨w, hwr, hwl⟩ := reset_of_lam hsync
  refine ⟨w, hwr, ?_⟩
  rw [hwl]
  have hn21 : 2 ^ (bExpFrom kK0 9 + 4) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by norm_num)) 4)) hn
  have h21 := sec21_explicit_from kK0 hsc hsync hn21
  rcases h21 with ⟨i, hi, hD⟩ | hsmall
  · set kη := bExpFrom kK0 i + 8
    set ti := ⌊(1 / (2 : ℝ) ^ bExpFrom kK0 (i + 1)) * N ^ 2⌋₊
    have hkh : (kK0 + 10) ≤ kη := by
      have h0 : bExpFrom kK0 0 ≤ bExpFrom kK0 i := bExpFrom_mono kK0 (Nat.zero_le i)
      have hb0 : bExpFrom kK0 0 = kK0 + 30 := rfl
      omega
    have hkPsi_le : kPsi kη ≤ bExpFrom kK0 (i + 1) := le_max_right _ _
    have hbi_le : bExpFrom kK0 (i + 1) ≤ bExpFrom kK0 9 := bExpFrom_mono kK0 (by omega)
    have hti : (ti : ℝ) ≤ (1 / (2 : ℝ) ^ kPsi kη) * N ^ 2 :=
      (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right (inv_pow_le hkPsi_le) (sq_nonneg N))
    have hn_setup : 2 ^ (2 * kPsi kη + 4) ≤ n :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn
    obtain ⟨Su, J, htiL, hPbig, he, hB, hL, hP, hJ, hJB⟩ := setup_explicit (δ := δ) kη ti hti hn_setup
    have hn_A : 2 ^ (kηAExp kη + 10) ≤ n :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by have := kηAExp_add10_le_kPsi kη; omega)) hn_setup
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 0 < n)
    set c : ℝ := ((n - Su.m : ℕ) : ℝ) / N
    have hc_lo : 1 / (2 : ℝ) ^ kη ≤ c := by
      obtain ⟨y, hy, hd⟩ := Dmax_spec (δ := δ) ti
      have h1 := Su.hopt y (hy.trans htiL)
      have h2 := card_img_add_defi (δ := δ) y
      have hDC : Dmax δ ti ≤ n - Su.m := by
        have : Su.m = (img δ univ Su.v).card := rfl
        omega
      rw [le_div_iff₀ hNpos]
      exact hD.le.trans (Nat.cast_le.mpr hDC)
    have hc_hi : c ≤ 1 := by rw [div_le_one hNpos]; exact Nat.cast_le.mpr (Nat.sub_le n Su.m)
    have h2c0 : 2 * c0From kK0 ≤ 1 / (2 : ℝ) ^ (kgExp kη + 1) :=
      two_mul_c0From_le kK0 i (by omega)
    have hbound : (lam δ (n - 1) : ℝ) ≤ (1 / 8 - 1 / (2 : ℝ) ^ (kgExp kη + 1)) * N ^ 3 := by
      by_cases h1 : c ≤ 1 / 3 - 1 / 1000
      · exact contra_I_explicit kK0 hsc hsync Su J kη hkh (Or.inl ⟨hc_lo, h1⟩) hPbig he hB hL hP hJ hJB hn_A
      · push Not at h1
        by_cases h2 : c ≤ 1 / 2 - 1 / (2 : ℝ) ^ ((kK0 + 10) + 5)
        · exact contra_mid_explicit kK0 hsc hsync Su J kη hkh h1.le h2 hPbig he hB hL hP hJ hJB hn_A
        · push Not at h2
          by_cases h3 : c ≤ 1 / 2 + 1 / (2 : ℝ) ^ ((kK0 + 10) + 5)
          · exact contra_half_explicit kK0 hkK0 hsc hsync Su J kη hkh h2.le h3 hPbig he hB hL hP hJ hJB hn_A
          · push Not at h3
            exact contra_I_explicit kK0 hsc hsync Su J kη hkh (Or.inr ⟨h3.le, hc_hi⟩) hPbig he hB hL hP hJ hJB hn_A
    exact hbound.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h2c0 _) hN3)
  · have h2c0 : 2 * c0From kK0 ≤ 1 / 256 := two_mul_c0From_le_inv_256 kK0
    exact hsmall.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h2c0 _) hN3)


end ParametricExplicit

private lemma cerny_main_from_sc (N0 : ℕ) (hN01_nat : 1 ≤ N0) (c0val : ℝ)
    (hc0pos : 0 < c0val) (h2c0 : 2 * c0val ≤ 1 / 256)
    (hSC : ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (α : Type u) (δ : Q → α → Q),
      StronglyConnected δ → Synchronizing δ → N0 ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (1 / 8 - 2 * c0val) * (Fintype.card Q : ℝ) ^ 3) :
    ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (1 / 8 - c0val) * (Fintype.card Q : ℝ) ^ 3 := by
  set ρ' : ℝ := 1 / 8 - 2 * c0val
  have hρ'0 : 0 ≤ ρ' := by dsimp only [ρ']; linarith only [h2c0]
  set N1 := ⌈4 / c0val⌉₊
  have hN1 : 4 / c0val ≤ (N1 : ℝ) := Nat.le_ceil _
  refine ⟨max (N0 ^ 2) (N1 + 1), ?_⟩
  intro Q _ _ α δ hsync hN
  obtain ⟨w, hw, hl⟩ := reduce_sc hρ'0 (fun Q' _ _ δ' hsc hsy hn => hSC Q' α δ' hsc hsy hn) Q δ hsync
  refine ⟨w, hw, hl.trans ?_⟩
  set n : ℝ := (Fintype.card Q : ℝ)
  have hnN1 : (N1 : ℝ) + 1 ≤ n := by
    have h := Nat.cast_le (α := ℝ).mpr ((le_max_right _ _).trans hN)
    push_cast at h; exact h
  have hnN0 : (N0 : ℝ) ^ 2 ≤ n := by
    have h := Nat.cast_le (α := ℝ).mpr ((le_max_left _ _).trans hN)
    push_cast at h; exact h
  have hc0n : 4 ≤ c0val * n := by
    have h1 : 4 ≤ (N1 : ℝ) * c0val := (div_le_iff₀ hc0pos).1 hN1
    have h2 : (N1 : ℝ) ≤ n := by linarith only [hnN1]
    have h3 : (N1 : ℝ) * c0val ≤ n * c0val := mul_le_mul_of_nonneg_right h2 hc0pos.le
    linarith only [h1, h3]
  have hn2 : n ^ 2 ≤ c0val / 4 * n ^ 3 := by
    have := mul_le_mul_of_nonneg_right hc0n (sq_nonneg n)
    linarith only [this]
  have hN01 : (1 : ℝ) ≤ (N0 : ℝ) := Nat.one_le_cast.mpr hN01_nat
  have hN03 : (N0 : ℝ) ^ 3 ≤ n ^ 2 := by
    have h3 : (N0 : ℝ) ^ 3 ≤ (N0 : ℝ) ^ 4 := pow_le_pow_right₀ hN01 (by norm_num)
    have h4 : (N0 : ℝ) ^ 4 = ((N0 : ℝ) ^ 2) ^ 2 := by ring
    have h5 : ((N0 : ℝ) ^ 2) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hnN0 2
    linarith only [h3, h4, h5]
  have hN0_bd : (N0 : ℝ) ^ 3 ≤ c0val / 4 * n ^ 3 := hN03.trans hn2
  have hc0n3 : 0 ≤ c0val * n ^ 3 := mul_nonneg hc0pos.le (pow_nonneg (by positivity) 3)
  dsimp only [ρ']; linarith only [hn2, hN0_bd, hc0n3]

private lemma cerny_main_explicit_from (kK0 : ℕ) (hkK0 : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kK0) :
    ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (1 / 8 - c0From kK0) * (Fintype.card Q : ℝ) ^ 3 :=
  cerny_main_from_sc.{u} (2 ^ (2 * bExpFrom kK0 9 + 4))
    (Nat.one_le_pow _ _ (by norm_num))
    (c0From kK0) (by unfold c0From; positivity) (two_mul_c0From_le_inv_256 kK0)
    (fun Q _ _ α δ hsc hsync hn => cerny_sc_explicit_core.{u} kK0 hkK0 Q α δ hsc hsync hn)

/-- Main explicit theorem: every synchronizing automaton with sufficiently many states
has a reset word of length at most `(1/8 - c0) * n³`. -/
theorem cerny_main_explicit : ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (α : Type u) (δ : Q → α → Q), Synchronizing δ → N ≤ Fintype.card Q →
      ∃ w : List α, IsReset δ w ∧ (w.length : ℝ) ≤ (1 / 8 - c0) * (Fintype.card Q : ℝ) ^ 3 :=
  cerny_main_explicit_from.{u} kKHalf kKHalf_ge

/-- Explicit asymptotic upper bound on `Rmax n`. -/
theorem Rmax_bound_explicit : ∃ N : ℕ, ∀ n ≥ N,
    (Rmax n : ℝ) ≤ (1 / 8 - c0) * (n : ℝ) ^ 3 := by
  obtain ⟨N, H⟩ := cerny_main_explicit.{0}
  refine ⟨N, fun n hn => ?_⟩
  have hnn : 0 ≤ (1 / 8 - c0) * (n : ℝ) ^ 3 := mul_nonneg (by linarith [c0_lt_eighth]) (by positivity)
  set S : Set ℕ := {ℓ | ∃ (α : Type) (δ : Fin n → α → Fin n), Synchronizing δ ∧ rt δ = ℓ}
  have hbd : ∀ ℓ ∈ S, (ℓ : ℝ) ≤ (1 / 8 - c0) * (n : ℝ) ^ 3 := by
    rintro ℓ ⟨α, δ, hs, rfl⟩
    obtain ⟨w, hw, hl⟩ := H (Fin n) α δ hs (by simpa using hn)
    simp only [Fintype.card_fin] at hl
    have : rt δ ≤ w.length := by
      classical
      have h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ IsReset δ w := ⟨_, w, rfl, hw⟩
      unfold rt; rw [dite_eq_left h]; exact Nat.find_min' h ⟨w, rfl, hw⟩
    exact (by exact_mod_cast this : (rt δ : ℝ) ≤ w.length).trans hl
  show ((sSup S : ℕ) : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨⌊(1 / 8 - c0) * (n : ℝ) ^ 3⌋₊, fun ℓ hℓ => Nat.le_floor (hbd ℓ hℓ)⟩
    exact hbd _ (Nat.sSup_mem hne hbdd)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]; simpa using hnn

/-- Explicit asymptotic upper bound: `limsup Rmax(n) / n³ ≤ 1/8 - 1 / 2 ^ c0Exp`. -/
theorem limsup_Rmax_le_explicit :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop ≤ 1 / 8 - c0 := by
  obtain ⟨N, H⟩ := Rmax_bound_explicit
  have hev : ∀ᶠ n in atTop, (Rmax n : ℝ) / (n : ℝ) ^ 3 ≤ 1 / 8 - c0 := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    rw [div_le_iff₀ (by positivity)]
    exact H n ((le_max_left _ _).trans hn)
  have hco : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall (fun n => by positivity))
  exact Filter.limsup_le_of_le hco hev

/-- Strict qualitative corollary: `limsup Rmax(n) / n³ < 1/8`. -/
theorem limsup_Rmax_lt :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop < 1 / 8 :=
  lt_of_le_of_lt limsup_Rmax_le_explicit (by linarith [c0_pos])

end Cerny
