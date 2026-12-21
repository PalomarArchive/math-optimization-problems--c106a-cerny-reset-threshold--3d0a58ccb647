module
public import Cerny.Bound
public import Cerny.Sec21
public import Cerny.FirstHalf
public import Cerny.Calc18
public import Cerny.Spectral
public import Cerny.Section45
public import Cerny.Section6

@[expose] public section

/-!
# Explicit finitary core replacing the ultrafilter/compactness layers

Modifications (Apache-2.0 §4(b)):
- Reuses `Mdeg_le`, `round_core`, `lam_bound`, `sum_card_sdiff_le` from `Sec21Asymp`,
  `integral_gc_mono`, `sum_steps`, `sum_steps_pen`, `integral_gc_close` from `Sum18`,
  and `two_mul_le_pairsE_of_incomp` from `TauB`, without any `Ultrafilter`, `exists_ulim`,
  or `isCompact_Icc`.
- Replaces all asymptotic limits with explicit finite thresholds `N` parameterized by `kη`
  from `Cerny.Bound`, and generalizes `caseA` to `x0 := max c (1 - 2s)` so the near-`1/2`
  strip is closed quantitatively with no `half_claim` limit argument.
-/

open Finset

namespace Cerny

private lemma pow_two_cast_le {k n : ℕ} (h : 2 ^ k ≤ n) : (2 : ℝ) ^ k ≤ (n : ℝ) := by
  have hc : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc

private lemma filter_adj_card_eq {Q : Type*} (p : Q → Prop) (X : Finset Q)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter Q p d1 X).card = (@Finset.filter Q p d2 X).card := by
  congr 1; ext x; simp

/-! ### Reused finite lemmas (Sections 2.1 and 6) -/

section FiniteBase

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

lemma Mdeg_le' (a : ℕ) : Mdeg δ a ≤ Fintype.card Q := by
  classical
  unfold Mdeg
  apply Finset.sup_le
  intro q _
  unfold degE
  exact (card_filter_le _ _).trans_eq card_univ

theorem round_core' (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    {S : Finset Q} (hS2 : 2 ≤ S.card) {V l U N : ℕ}
    (hS : ∀ w : List α, w.length ≤ V → (img δ S w).card = S.card)
    (hl : Fintype.card Q - 1 ≤ l) (hN : 1 ≤ N) (hUV : U + 2 * l * N ≤ V) :
    2 * U * N * S.card ≤ 2 * Fintype.card Q ^ 3 + 3 * Fintype.card Q ^ 2 * N * Dmax δ l +
      2 * U * N * (Wset δ S V \ Wset δ S l).card := by
  classical
  set n := Fintype.card Q with hn
  obtain ⟨i, hi, hdrop⟩ := exists_small_drop (fun j => n - Mdeg δ (U + 2 * l * j))
    (fun j => by
      have := Mdeg_mono (δ := δ) (show U + 2 * l * j ≤ U + 2 * l * (j + 1) by nlinarith)
      omega)
    N n hN (by omega)
  have e2 : U + 2 * l * i + 2 * l = U + 2 * l * (i + 1) := by ring
  have huV : U + 2 * l * i + 2 * l ≤ V := by
    rw [e2]; have : 2 * l * (i + 1) ≤ 2 * l * N := Nat.mul_le_mul_left _ hi; omega
  have hDl : ∀ w : List α, w.length ≤ l → defi δ w ≤ Dmax δ l := fun w hw => le_Dmax hw
  have h21 := step21 hsc hS huV hl hDl
  have hE := edges_Mdeg hsync hS2 hS huV
  have hM0 := Mdeg_mono (δ := δ) (show U + 2 * l * i ≤ U + 2 * l * i + 2 * l by omega)
  have hMle := Mdeg_le' (δ := δ) (U + 2 * l * i + 2 * l)
  have hWsub : (Wset δ S (U + 2 * l * i + 2 * l) \ Wset δ S l).card ≤
      (Wset δ S V \ Wset δ S l).card :=
    card_le_card (sdiff_subset_sdiff (Wset_mono S huV) le_rfl)
  have hSn : S.card ≤ n := card_le_univ S
  rw [e2] at h21 hE hM0 hMle hWsub
  set M0 := Mdeg δ (U + 2 * l * i)
  set M1 := Mdeg δ (U + 2 * l * (i + 1))
  set X' := (Wset δ S (U + 2 * l * (i + 1)) \ Wset δ S l).card
  set X := (Wset δ S V \ Wset δ S l).card
  set D := Dmax δ l
  set σ := S.card
  obtain ⟨Δ, hΔ⟩ := Nat.exists_eq_add_of_le hM0
  have e3 : n - M0 - (n - M1) = Δ := by omega
  rw [e3] at hdrop
  have e4 : M1 + 2 * D - M0 = Δ + 2 * D := by omega
  rw [e4] at h21
  have c1 : σ * M1 ≤ 2 * n * Δ + 3 * n * D + M1 * X := by
    have a1 : σ * M1 = σ * M0 + σ * Δ := by rw [hΔ]; ring
    have a2 : σ * D ≤ n * D := Nat.mul_le_mul_right _ hSn
    have a3 : σ * Δ ≤ n * Δ := Nat.mul_le_mul_right _ hSn
    have a4 : M1 * X' ≤ M1 * X := Nat.mul_le_mul_left _ hWsub
    have a5 : n * (Δ + 2 * D) = n * Δ + 2 * (n * D) := by ring
    rw [a5] at h21; nlinarith
  have c2 : N * (σ * M1) ≤ 2 * n * n + 3 * n * N * D + N * M1 * X := by
    have b1 := Nat.mul_le_mul_left N c1
    have b2 : N * (2 * n * Δ) = 2 * n * (N * Δ) := by ring
    have b3 : 2 * n * (N * Δ) ≤ 2 * n * n := Nat.mul_le_mul_left _ hdrop
    have b4 : N * (2 * n * Δ + 3 * n * D + M1 * X) =
        N * (2 * n * Δ) + 3 * n * N * D + N * M1 * X := by ring
    omega
  have c3 : N * M1 * (σ - X) ≤ 2 * n * n + 3 * n * N * D := by
    rcases le_or_gt σ X with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · obtain ⟨Y, hY⟩ := Nat.exists_eq_add_of_le h.le
      have : σ - X = Y := by omega
      rw [this]
      have e5 : N * (σ * M1) = N * M1 * Y + N * M1 * X := by rw [hY]; ring
      omega
  have c4 : 2 * U ≤ n * M1 := by
    have : U ≤ U + 2 * l * (i + 1) := Nat.le_add_right _ _
    rw [← hn] at hE; omega
  have c5 : 2 * U * N * (σ - X) ≤ 2 * n ^ 3 + 3 * n ^ 2 * N * D := by
    calc 2 * U * N * (σ - X) = 2 * U * (N * (σ - X)) := by ring
      _ ≤ n * M1 * (N * (σ - X)) := Nat.mul_le_mul_right _ c4
      _ = n * (N * M1 * (σ - X)) := by ring
      _ ≤ n * (2 * n * n + 3 * n * N * D) := Nat.mul_le_mul_left _ c3
      _ = 2 * n ^ 3 + 3 * n ^ 2 * N * D := by ring
  have c6 : 2 * U * N * σ ≤ 2 * U * N * (σ - X) + 2 * U * N * X := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem lam_bound' (hsync : Synchronizing δ) [Nonempty Q] (F c : ℕ)
    (H : ∀ S : Finset Q, F < S.card → ∃ w : List α, w.length ≤ c ∧ (img δ S w).card < S.card) :
    2 * lam δ (Fintype.card Q - 1) ≤ 2 * Fintype.card Q * c + F * Fintype.card Q ^ 2 := by
  classical
  set n := Fintype.card Q
  set r0 := n - 1 - F
  have hr0le : r0 ≤ n - 1 := by omega
  have ht1 := lam_telescope (δ := δ) hsync hr0le le_rfl
  have ht0 := lam_telescope (δ := δ) hsync (Nat.zero_le r0) hr0le
  have hlam0 : lam δ 0 = 0 := by
    have := lam_le (δ := δ) (r := 0) (w := []) (Nat.zero_le _); simpa using this
  have hhead : ∀ r ∈ Ico 0 r0, lam δ (r + 1) - lam δ r ≤ c := by
    intro r hr; rw [mem_Ico] at hr
    obtain ⟨w, hwl, hw⟩ := lam_spec (δ := δ) hsync (show r ≤ n - 1 by omega)
    by_cases hlt : lam δ r < lam δ (r + 1)
    · have hde := defi_eq_of_lt hsync (show r + 1 ≤ n - 1 by omega) hlt hwl hw
      have hc := card_img_add_defi (δ := δ) w
      obtain ⟨w', hw'l, hw'⟩ := H (img δ univ w) (by omega)
      have := lam_succ_le (δ := δ) hw hw'; omega
    · omega
  have htail : ∀ r ∈ Ico r0 (n - 1), 2 * (lam δ (r + 1) - lam δ r) ≤ n * (n - 1) := by
    intro r hr; rw [mem_Ico] at hr; exact delta_le_choose hsync (by omega)
  have hs1 : ∑ r ∈ Ico 0 r0, (lam δ (r + 1) - lam δ r) ≤ r0 * c := by
    simpa using sum_le_card_nsmul (Ico 0 r0) _ c hhead
  have hs2 : 2 * ∑ r ∈ Ico r0 (n - 1), (lam δ (r + 1) - lam δ r) ≤
      (n - 1 - r0) * (n * (n - 1)) := by
    rw [mul_sum]; simpa using sum_le_card_nsmul (Ico r0 (n - 1)) _ (n * (n - 1)) htail
  have hA : r0 * c ≤ n * c := Nat.mul_le_mul_right c (by omega)
  have e2nc : 2 * n * c = 2 * (n * c) := by ring
  have hB : (n - 1 - r0) * (n * (n - 1)) ≤ F * n ^ 2 := by
    have h1 : n - 1 - r0 ≤ F := by omega
    have h2 : n * (n - 1) ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact Nat.mul_le_mul h1 h2
  rw [ht1, ht0, hlam0]; omega

omit [Fintype Q] in
lemma sum_card_sdiff_le' (T : ℕ → Finset Q) (hT : ∀ i, T (i + 1) ⊆ T i) (m : ℕ) :
    ∑ i ∈ range m, (T i \ T (i + 1)).card + (T m).card = (T 0).card := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, add_assoc, card_sdiff_add_card_eq_card (hT m), ih]

lemma integral_gc_mono' {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    ∫ x in a..b, gc c x ≤ ∫ x in (0 : ℝ)..b, gc c x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (gc_intervalIntegrable c 0 a)
    (gc_intervalIntegrable c a b)]
  have : 0 ≤ ∫ x in (0 : ℝ)..a, gc c x :=
    intervalIntegral.integral_nonneg ha (fun x _ => gc_nonneg hc0 hc1)
  linarith

theorem sum_steps_pen' (hsync : Synchronizing δ) [Nonempty Q] {c ε ε0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hε : 0 ≤ ε) (hε0 : 0 ≤ ε0) {a : ℕ} (ha : a ≤ Fintype.card Q - 1) (hn : 2 ≤ Fintype.card Q)
    (pen : ℕ → ℝ) (_hpen0 : ∀ r, 0 ≤ pen r)
    (hpenbad : ∀ r, ((Fintype.card Q - r : ℕ) : ℝ) < ε0 * Fintype.card Q → pen r = 0)
    (hstep : ∀ r : ℕ, a ≤ r → r + 2 ≤ Fintype.card Q →
      ε0 * Fintype.card Q ≤ ((Fintype.card Q - r : ℕ) : ℝ) →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) + pen r ≤
        (gc c (((Fintype.card Q - r : ℕ) : ℝ) / Fintype.card Q) + ε) *
          (Fintype.card Q : ℝ) ^ 2) :
    (∑ r ∈ Ico a (Fintype.card Q - 1), ((lam δ (r + 1) - lam δ r : ℕ) : ℝ)) +
      ∑ r ∈ Ico a (Fintype.card Q - 1), pen r ≤
      (Fintype.card Q : ℝ) ^ 3 *
          (∫ x in (0 : ℝ)..(((Fintype.card Q - a : ℕ) : ℝ) / Fintype.card Q), gc c x) +
        ε * (Fintype.card Q : ℝ) ^ 3 + (ε0 * Fintype.card Q + 1) * (Fintype.card Q : ℝ) ^ 2 / 2 := by
  classical
  set n := Fintype.card Q
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set I := Ico a (n - 1)
  let g : ℕ → ℝ := fun r => gc c (((n - r : ℕ) : ℝ) / n)
  let bad : Finset ℕ := I.filter (fun r => ((n - r : ℕ) : ℝ) < ε0 * n)
  have hpt : ∀ r ∈ I, ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) + pen r ≤
      (g r + ε) * (n : ℝ) ^ 2 + (if r ∈ bad then (n : ℝ) ^ 2 / 2 else 0) := by
    intro r hr; rw [mem_Ico] at hr
    have hg0 : 0 ≤ g r := gc_nonneg hc0 hc1
    by_cases hb : r ∈ bad
    · rw [ite_eq_left hb]
      have h1 := delta_le_choose (δ := δ) hsync (show r + 1 ≤ n - 1 by omega)
      have h1R : 2 * ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have : ((2 * (lam δ (r + 1) - lam δ r) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ n by omega),
          Nat.cast_one] at this
        exact this
      have : 0 ≤ (g r + ε) * (n : ℝ) ^ 2 := by positivity
      have e : (n : ℝ) * ((n : ℝ) - 1) = (n : ℝ) ^ 2 - n := by ring
      rw [hpenbad r (mem_filter.1 hb).2]; linarith
    · rw [ite_eq_right hb]
      have : ε0 * n ≤ ((n - r : ℕ) : ℝ) := by
        by_contra h; push Not at h; exact hb (mem_filter.2 ⟨mem_Ico.2 hr, h⟩)
      linarith [hstep r hr.1 (by omega) this]
  have hsum1 := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_add_distrib, sum_const] at hsum1
  have hbad : (bad.card : ℝ) ≤ ε0 * n + 1 := by
    have hsub : bad.card ≤ (range ⌈ε0 * n⌉₊).card := by
      apply card_le_card_of_injOn (fun r => n - r)
      · intro r hr
        simp only [bad, coe_filter, Set.mem_ofPred_eq] at hr
        simp only [coe_range, Set.mem_Iio]
        have h2 : ((n - r : ℕ) : ℝ) < ⌈ε0 * n⌉₊ := lt_of_lt_of_le hr.2 (Nat.le_ceil _)
        exact_mod_cast h2
      · intro r hr r' hr' h
        simp only [bad, coe_filter, Set.mem_ofPred_eq, I, mem_Ico] at hr hr'
        simp only at h; omega
    rw [card_range] at hsub
    have : (bad.card : ℝ) ≤ ⌈ε0 * n⌉₊ := by exact_mod_cast hsub
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε0 * n by positivity)]
  have hbadsum : ∑ r ∈ I, (if r ∈ bad then (n : ℝ) ^ 2 / 2 else 0) = bad.card * ((n : ℝ) ^ 2 / 2) := by
    rw [← sum_filter]
    have : I.filter (fun r => r ∈ bad) = bad := by ext r; simp only [mem_filter, bad]; tauto
    rw [this, sum_const, nsmul_eq_mul]
  have hreidx : ∑ r ∈ I, g r = ∑ k ∈ Ioc 1 (n - a), gc c ((k : ℝ) / n) := by
    apply sum_nbij' (fun r => n - r) (fun k => n - k)
    · intro r hr; rw [mem_Ico] at hr; rw [mem_Ioc]; omega
    · intro k hk; rw [mem_Ioc] at hk; rw [mem_Ico]; omega
    · intro r hr; rw [mem_Ico] at hr; omega
    · intro k hk; rw [mem_Ioc] at hk; omega
    · intro r _; rfl
  have hrie := sum_gc_le hc0 hc1 n 1 (n - a) (by omega) (by omega)
  have hmono := integral_gc_mono' hc0 hc1 (a := ((1 : ℕ) : ℝ) / n) (b := (((n - a : ℕ) : ℕ) : ℝ) / n)
    (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ n - a by omega)) hnpos.le)
  have hG : ∑ r ∈ I, g r ≤ n * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by
    rw [hreidx]; exact hrie.trans (mul_le_mul_of_nonneg_left hmono hnpos.le)
  have hIcard : (I.card : ℝ) ≤ n := by
    rw [Nat.card_Ico]; exact_mod_cast (show n - 1 - a ≤ n by omega)
  rw [hbadsum] at hsum1; rw [nsmul_eq_mul] at hsum1
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have k1 : (∑ r ∈ I, g r) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 3 * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by
    have := mul_le_mul_of_nonneg_right hG hn2; nlinarith
  have k2 : (I.card : ℝ) * ε * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hIcard (by positivity : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2); nlinarith
  have k3 : (bad.card : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (ε0 * n + 1) * (n : ℝ) ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hbad (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2); linarith
  have e1 : (∑ x ∈ I, g x + (I.card : ℝ) * ε) * (n : ℝ) ^ 2 =
      (∑ x ∈ I, g x) * (n : ℝ) ^ 2 + (I.card : ℝ) * ε * (n : ℝ) ^ 2 := by ring
  linarith [hsum1, e1, k1, k2, k3]

theorem sum_steps' (hsync : Synchronizing δ) [Nonempty Q] {c ε ε0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hε : 0 ≤ ε) (hε0 : 0 ≤ ε0) {a : ℕ} (ha : a ≤ Fintype.card Q - 1) (hn : 2 ≤ Fintype.card Q)
    (hstep : ∀ r : ℕ, a ≤ r → r + 2 ≤ Fintype.card Q →
      ε0 * Fintype.card Q ≤ ((Fintype.card Q - r : ℕ) : ℝ) →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤
        (gc c (((Fintype.card Q - r : ℕ) : ℝ) / Fintype.card Q) + ε) *
          (Fintype.card Q : ℝ) ^ 2) :
    (∑ r ∈ Ico a (Fintype.card Q - 1), ((lam δ (r + 1) - lam δ r : ℕ) : ℝ)) ≤
      (Fintype.card Q : ℝ) ^ 3 *
          (∫ x in (0 : ℝ)..(((Fintype.card Q - a : ℕ) : ℝ) / Fintype.card Q), gc c x) +
        ε * (Fintype.card Q : ℝ) ^ 3 + (ε0 * Fintype.card Q + 1) * (Fintype.card Q : ℝ) ^ 2 / 2 := by
  have := sum_steps_pen' hsync hc0 hc1 hε hε0 ha hn (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ => rfl) (fun r h1 h2 h3 => by simpa using hstep r h1 h2 h3)
  simpa using this

lemma integral_gc_close' {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..a, gc c x ≤ (∫ x in (0 : ℝ)..b, gc c x) + |a - b| / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b) (gc_intervalIntegrable c 0 b)
    (gc_intervalIntegrable c b a)]
  have h : ‖∫ x in b..a, gc c x‖ ≤ 1 / 2 * |a - b| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx0 : 0 ≤ x := by
      rcases le_total b a with h | h
      · rw [Set.uIoc_of_le h] at hx; linarith [hx.1]
      · rw [Set.uIoc_of_ge h] at hx; linarith [hx.1]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [gc_nonneg (s := x) hc0 hc1], gc_le_half hc0 hc1 hx0⟩
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self (∫ x in b..a, gc c x)]

lemma two_mul_le_pairsE_of_incomp' (hsync : Synchronizing δ) {S : Finset Q} (hk : 2 ≤ S.card)
    {t' t : ℕ} (htt : t ≤ t') (hS : ∀ w : List α, w.length ≤ t' → (img δ S w).card = S.card) :
    2 * t ≤ (pairsE δ t univ).card := by
  have hcomp : ∃ w : List α, (img δ S w).card < S.card := by
    obtain ⟨w0, hw0⟩ := hsync
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    exact ⟨w0, card_img_lt_of_ne hp hq hpq (hw0 p q)⟩
  obtain ⟨τ, -, ⟨w1, hw1l, hw1⟩, ⟨C⟩⟩ := exists_chain δ S hcomp
  have hτ : t ≤ τ := by
    by_contra h; push Not at h; have := hS w1 (by omega); omega
  exact C.two_mul_le_pairsE t hτ

end FiniteBase

/-! ### Explicit quantitative Section 2.1 ladder -/

section Sec21Explicit

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

open Classical in
/-- One explicit round of Section 2.1: if `Dmax(⌊b_next n²⌋) ≤ n / 2^(kb+8)`, then every set of
size at least `(15/64) n` incompressible through `⌊b n²⌋` expands `W_b \ W_{b_next}` by `|S|/2`. -/
lemma sec21_round_exp (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (kb kb' : ℕ) (hkb' : 2 * kb + 9 ≤ kb')
    (hn : 2 ^ (kb' + 4) ≤ Fintype.card Q)
    (hD : (Dmax δ ⌊(1 / (2 : ℝ) ^ kb') * (Fintype.card Q : ℝ) ^ 2⌋₊ : ℝ) ≤
      (1 / (2 : ℝ) ^ (kb + 8)) * Fintype.card Q)
    {S : Finset Q} (hS : (15 : ℝ) / 64 * Fintype.card Q ≤ S.card)
    (hSc : ∀ w : List α, w.length ≤ ⌊(1 / (2 : ℝ) ^ kb) * (Fintype.card Q : ℝ) ^ 2⌋₊ →
      (img δ S w).card = S.card) :
    S.card ≤ 2 * (Wset δ S ⌊(1 / (2 : ℝ) ^ kb) * (Fintype.card Q : ℝ) ^ 2⌋₊ \
      Wset δ S ⌊(1 / (2 : ℝ) ^ kb') * (Fintype.card Q : ℝ) ^ 2⌋₊).card := by
  set n := Fintype.card Q
  set nn : ℝ := (n : ℝ)
  set b : ℝ := 1 / (2 : ℝ) ^ kb
  set a : ℝ := 1 / (2 : ℝ) ^ kb'
  set N : ℕ := 2 ^ (kb + 7)
  have hNpos : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNpos)
  have hN_eq : (N : ℝ) = (2 : ℝ) ^ (kb + 7) := by simp only [N]; push_cast; ring
  have hnR : (2 : ℝ) ^ (kb' + 4) ≤ nn := pow_two_cast_le hn
  have hnpos : (0 : ℝ) < nn := lt_of_lt_of_le (by positivity) hnR
  have hana : 1 ≤ a * nn := by
    have h1 : (2 : ℝ) ^ kb' ≤ nn := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hnR
    have : a * nn = nn / (2 : ℝ) ^ kb' := by simp only [a]; ring
    rw [this, one_le_div (by positivity)]; exact h1
  have hbnb : 4 ≤ b * nn := by
    have h1 : (2 : ℝ) ^ (kb + 2) ≤ nn := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hnR
    have : b * nn = nn / (2 : ℝ) ^ kb := by simp only [b]; ring
    rw [this, le_div_iff₀ (by positivity)]
    calc (4 : ℝ) * 2 ^ kb = 2 ^ (kb + 2) := by rw [pow_add]; ring
      _ ≤ nn := h1
  have haN : a * (N : ℝ) ≤ b / 4 := by
    have h1 : (1 : ℝ) / 2 ^ kb' ≤ 1 / 2 ^ (2 * kb + 9) := inv_pow_le hkb'
    have h2 : (1 : ℝ) / 2 ^ (2 * kb + 9) * (2 : ℝ) ^ (kb + 7) = 1 / 2 ^ kb / 4 := by
      have : (2 : ℝ) ^ (2 * kb + 9) = 2 ^ kb * 2 ^ (kb + 7) * 4 := by
        rw [show (2 : ℝ) ^ kb * 2 ^ (kb + 7) * 4 = 2 ^ kb * 2 ^ (kb + 7) * 2 ^ 2 by norm_num,
          ← pow_add, ← pow_add]; congr 1; omega
      rw [this]; field_simp
    calc a * (N : ℝ) = a * (2 : ℝ) ^ (kb + 7) := by rw [hN_eq]
      _ ≤ (1 / 2 ^ (2 * kb + 9)) * (2 : ℝ) ^ (kb + 7) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = b / 4 := h2
  set V := ⌊b * nn ^ 2⌋₊
  set l := ⌊a * nn ^ 2⌋₊
  set U := ⌊b * nn ^ 2 / 2⌋₊
  have hl1 : n - 1 ≤ l := by
    apply Nat.le_floor
    have e : ((n - 1 : ℕ) : ℝ) ≤ nn := Nat.cast_le.mpr (Nat.sub_le n 1)
    nlinarith
  have hS2 : 2 ≤ S.card := by
    have h1 : (16 : ℝ) ≤ nn := le_trans (by
      have : (2 : ℝ) ^ 4 ≤ 2 ^ (kb' + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith) hnR
    have : (2 : ℝ) ≤ S.card := by linarith
    exact_mod_cast this
  have hUV : U + 2 * l * N ≤ V := by
    apply Nat.le_floor
    have h1 : (U : ℝ) ≤ b * nn ^ 2 / 2 := Nat.floor_le (by positivity)
    have h2 : (l : ℝ) ≤ a * nn ^ 2 := Nat.floor_le (by positivity)
    have h3 : (l : ℝ) * N ≤ a * nn ^ 2 * N := mul_le_mul_of_nonneg_right h2 hNposR.le
    have h4 : a * nn ^ 2 * N ≤ b / 4 * nn ^ 2 := by
      have := mul_le_mul_of_nonneg_right haN (sq_nonneg nn); nlinarith
    push_cast; nlinarith
  have hcore := round_core' hsc hsync hS2 hSc hl1 hNpos hUV
  have hDl' : 2 * (N : ℝ) * (Dmax δ l : ℝ) ≤ nn := by
    have : 2 * (N : ℝ) * (1 / (2 : ℝ) ^ (kb + 8)) = 1 := by
      rw [hN_eq]
      rw [show (2 : ℝ) ^ (kb + 8) = 2 * 2 ^ (kb + 7) by rw [pow_succ']; ]
      field_simp
    have h1 := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
    rw [← mul_assoc, this, one_mul] at h1
    exact h1
  have hUr : b * nn ^ 2 / 4 ≤ (U : ℝ) := by
    have h1 := Nat.lt_floor_add_one (b * nn ^ 2 / 2)
    have h3 : 4 ≤ b * nn ^ 2 := by
      have hnn1 : 1 ≤ nn := by
        have : (2 : ℝ) ^ 4 ≤ nn := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hnR
        linarith
      nlinarith
    linarith
  have hbζN : (16 : ℝ) ≤ b * (15 / 64) * N := by
    have h1 : b * (N : ℝ) = 128 := by
      rw [hN_eq]; simp only [b]
      rw [pow_add]; field_simp; norm_num
    nlinarith
  by_contra hcon; push Not at hcon
  have hX : 2 * ((Wset δ S V \ Wset δ S l).card : ℝ) < S.card := by exact_mod_cast hcon
  have hcoreR : 2 * (U : ℝ) * N * S.card ≤ 2 * nn ^ 3 + 3 * nn ^ 2 * N * (Dmax δ l : ℝ) +
      2 * (U : ℝ) * N * ((Wset δ S V \ Wset δ S l).card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hcore
    push_cast at this; simpa only [nn, n] using this
  set X : ℝ := ((Wset δ S V \ Wset δ S l).card : ℝ)
  set σ : ℝ := (S.card : ℝ)
  set D : ℝ := (Dmax δ l : ℝ)
  have hUN : 0 < (U : ℝ) * N := mul_pos (lt_of_lt_of_le (by positivity) hUr) hNposR
  have k1 : (U : ℝ) * N * σ < 2 * nn ^ 3 + 3 * nn ^ 2 * N * D := by
    have := mul_lt_mul_of_pos_left hX hUN; linarith
  have k2 : 4 * nn ^ 3 ≤ (U : ℝ) * N * σ := by
    have m1 : b * nn ^ 2 / 4 * N ≤ (U : ℝ) * N := mul_le_mul_of_nonneg_right hUr hNposR.le
    have m2 : b * nn ^ 2 / 4 * N * (15 / 64 * nn) ≤ (U : ℝ) * N * σ :=
      mul_le_mul m1 hS (by positivity) (by positivity)
    have m3 : 4 * nn ^ 3 ≤ b * nn ^ 2 / 4 * N * (15 / 64 * nn) := by
      have : b * nn ^ 2 / 4 * N * (15 / 64 * nn) = (b * (15 / 64) * N) * nn ^ 3 / 4 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hbζN (by positivity : (0 : ℝ) ≤ nn ^ 3)
      linarith
    linarith
  have k3 : 3 * nn ^ 2 * N * D ≤ 3 / 2 * nn ^ 3 := by
    have : 3 * nn ^ 2 * N * D = 3 / 2 * nn ^ 2 * (2 * N * D) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hDl' (by positivity : (0 : ℝ) ≤ 3 / 2 * nn ^ 2)]
  have : 0 < nn ^ 3 := by positivity
  linarith

/-- Quantitative Section 2.1 dichotomy on a single automaton: either some step `i < 9` produces
deficiency `> n / 2^(bExp i + 8)` at time `⌊n² / 2^(bExp (i+1))⌋₊`, or `λ_{n-1} ≤ (1/8 - 1/256) n³`. -/
theorem sec21_explicit_from (k0 : ℕ) (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (hn : 2 ^ (bExpFrom k0 9 + 4) ≤ Fintype.card Q) :
    (∃ i < 9, (1 / (2 : ℝ) ^ (bExpFrom k0 i + 8)) * Fintype.card Q <
        (Dmax δ ⌊(1 / (2 : ℝ) ^ (bExpFrom k0 (i + 1))) * (Fintype.card Q : ℝ) ^ 2⌋₊ : ℝ)) ∨
      (lam δ (Fintype.card Q - 1) : ℝ) ≤ (1 / 8 - 1 / 256) * (Fintype.card Q : ℝ) ^ 3 := by
  by_cases hD : ∃ i < 9, (1 / (2 : ℝ) ^ (bExpFrom k0 i + 8)) * Fintype.card Q <
      (Dmax δ ⌊(1 / (2 : ℝ) ^ (bExpFrom k0 (i + 1))) * (Fintype.card Q : ℝ) ^ 2⌋₊ : ℝ)
  · exact Or.inl hD
  · right
    push Not at hD
    set n := Fintype.card Q
    set nn : ℝ := (n : ℝ)
    have hnR : (2 : ℝ) ^ (bExpFrom k0 9 + 4) ≤ nn := pow_two_cast_le hn
    have hcomp : ∀ S : Finset Q, (15 : ℝ) / 64 * nn ≤ S.card →
        ∃ w : List α, w.length ≤ ⌊(1 / (2 : ℝ) ^ 8) * nn ^ 2⌋₊ ∧ (img δ S w).card < S.card := by
      intro S hS
      by_contra hno; push Not at hno
      let Vs : ℕ → ℕ := fun i => ⌊(1 / (2 : ℝ) ^ (bExpFrom k0 i)) * nn ^ 2⌋₊
      have hVle : ∀ i, Vs i ≤ ⌊(1 / (2 : ℝ) ^ 8) * nn ^ 2⌋₊ := fun i =>
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right (inv_pow_le (eight_le_bExpFrom k0 i)) (sq_nonneg _))
      have hVanti : ∀ i, Vs (i + 1) ≤ Vs i := fun i =>
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right (inv_pow_le (bExpFrom_le_succ k0 i)) (sq_nonneg _))
      have hstep : ∀ i ∈ range 9, S.card ≤ 2 * (Wset δ S (Vs i) \ Wset δ S (Vs (i + 1))).card := by
        intro i hi; rw [mem_range] at hi
        apply sec21_round_exp hsc hsync (bExpFrom k0 i) (bExpFrom k0 (i + 1)) (le_max_left _ _)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (bExpFrom_mono k0 (show i + 1 ≤ 9 by omega)) 4)) hn)
          (hD i hi) hS
        intro w hw; exact le_antisymm (card_img_le _ _) (hno w (hw.trans (hVle i)))
      let T : ℕ → Finset Q := fun i => Wset δ S (Vs i)
      have htel := sum_card_sdiff_le' T (fun i => Wset_mono S (hVanti i)) 9
      have hsum : 9 * S.card ≤ 2 * ∑ i ∈ range 9, (T i \ T (i + 1)).card := by
        rw [mul_sum]; simpa using sum_le_sum hstep
      have hT0 : (T 0).card ≤ n := card_le_univ _
      have hfinR : (9 : ℝ) * S.card ≤ 2 * nn := by
        have := Nat.cast_le (α := ℝ).mpr (show 9 * S.card ≤ 2 * n by omega)
        push_cast at this; exact this
      have hnn_pos : 0 < nn := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (bExpFrom k0 9 + 4) := one_le_pow₀ (by norm_num)
        linarith
      nlinarith
    have hb := lam_bound' hsync ⌊(15 : ℝ) / 64 * nn⌋₊ ⌊(1 / (2 : ℝ) ^ 8) * nn ^ 2⌋₊ (fun S hS =>
      hcomp S (by
        have := Nat.lt_floor_add_one ((15 : ℝ) / 64 * nn)
        have h2 : ((⌊(15 : ℝ) / 64 * nn⌋₊ : ℕ) : ℝ) + 1 ≤ S.card := by exact_mod_cast hS
        linarith))
    have hbR : 2 * (lam δ (n - 1) : ℝ) ≤
        2 * nn * (⌊(1 / (2 : ℝ) ^ 8) * nn ^ 2⌋₊ : ℝ) + (⌊(15 : ℝ) / 64 * nn⌋₊ : ℝ) * nn ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).2 hb
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
    have h1 : (⌊(1 / (2 : ℝ) ^ 8) * nn ^ 2⌋₊ : ℝ) ≤ (1 / 256) * nn ^ 2 := by
      simpa [show (2 : ℝ) ^ 8 = 256 by norm_num] using Nat.floor_le (show (0 : ℝ) ≤ (1 / (2 : ℝ) ^ 8) * nn ^ 2 by positivity)
    have h2 : (⌊(15 : ℝ) / 64 * nn⌋₊ : ℝ) ≤ (15 / 64) * nn := Nat.floor_le (by positivity)
    have hnn0 : 0 ≤ nn := Nat.cast_nonneg _
    have h3 : 2 * nn * (⌊(1 / (2 : ℝ) ^ 8) * nn ^ 2⌋₊ : ℝ) ≤ 2 * nn * ((1 / 256) * nn ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (⌊(15 : ℝ) / 64 * nn⌋₊ : ℝ) * nn ^ 2 ≤ ((15 / 64) * nn) * nn ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith

theorem sec21_explicit (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (hn : 2 ^ (bExpFrom kKHalf 9 + 4) ≤ Fintype.card Q) :
    (∃ i < 9, (1 / (2 : ℝ) ^ (bExpFrom kKHalf i + 8)) * Fintype.card Q <
        (Dmax δ ⌊(1 / (2 : ℝ) ^ (bExpFrom kKHalf (i + 1))) * (Fintype.card Q : ℝ) ^ 2⌋₊ : ℝ)) ∨
      (lam δ (Fintype.card Q - 1) : ℝ) ≤ (1 / 8 - 1 / 256) * (Fintype.card Q : ℝ) ^ 3 :=
  sec21_explicit_from kKHalf hsc hsync hn

end Sec21Explicit

/-! ### Explicit Section 2.2 setup and Section 3 slow-degree bound -/

section SetupAndTau

open Classical

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- Explicit `Setup` and `J` whenever `t ≤ n² / 2^(kPsi kη)` and `n` exceeds an explicit bound. -/
theorem setup_explicit (kη t : ℕ)
    (ht : (t : ℝ) ≤ (1 / (2 : ℝ) ^ kPsi kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (2 * kPsi kη + 4) ≤ Fintype.card Q) :
    ∃ (Su : Setup δ) (J : ℕ),
      t ≤ Su.L ∧
      (2 : ℝ) ^ kKExp kη * Fintype.card Q < Su.P ∧
      (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q ∧
      (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2 ∧
      (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2 ∧
      (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2 ∧
      2 ^ (2 * kηAExp kη + 9) ≤ J ∧
      (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2 := by
  set n := Fintype.card Q
  set nn : ℝ := (n : ℝ)
  set P := n * (Nat.sqrt n + 1)
  set L0 := max P t
  set X := n ^ 2 / (L0 + P)
  set K := max 1 (Nat.log 2 X / 2)
  have hPn : n - 1 ≤ P := calc
    n - 1 ≤ n := Nat.sub_le _ _
    _ ≤ n * (Nat.sqrt n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨Su, hSuP, hSuL0, hSuL, hSue, -⟩ := exists_setup (δ := δ) P L0 K hPn (le_max_left _ _)
  have hnR : (2 : ℝ) ^ (2 * kPsi kη + 4) ≤ nn := pow_two_cast_le hn
  have hnpos : (0 : ℝ) < nn := lt_of_lt_of_le (by positivity) hnR
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 2 ^ (2 * kPsi kη + 4) := Nat.one_le_pow _ _ (by norm_num); omega
  -- P > 2^kK * n (since kK ≤ kM ≤ kPsi)
  have hkK_le : kKExp kη ≤ kPsi kη := kKExp_le_kPsi kη
  have hPbig : (2 : ℝ) ^ kKExp kη * nn < P := by
    have hs : 2 ^ kKExp kη ≤ Nat.sqrt n := Nat.le_sqrt.2 (by
      calc 2 ^ kKExp kη * 2 ^ kKExp kη = 2 ^ (2 * kKExp kη) := by rw [← pow_add, ← two_mul]
        _ ≤ 2 ^ (2 * kPsi kη + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := hn)
    have hsR : (2 : ℝ) ^ kKExp kη ≤ Nat.sqrt n := pow_two_cast_le hs
    have hPeq : (P : ℝ) = nn * ((Nat.sqrt n : ℝ) + 1) := by simp only [P, nn]; push_cast; ring
    rw [hPeq, mul_comm ((2 : ℝ) ^ kKExp kη) nn]
    exact mul_lt_mul_of_pos_left (by linarith) hnpos
  -- P ≤ n² / 2^kPsi
  have hPsmall : (P : ℝ) ≤ (1 / (2 : ℝ) ^ kPsi kη) * nn ^ 2 := by
    set s := Nat.sqrt n
    have hs2 : (s : ℝ) * s ≤ nn := by
      have h := Nat.cast_le (α := ℝ).mpr (Nat.sqrt_le n); push_cast at h; exact h
    have hs1 : (1 : ℝ) ≤ s := by
      have h : 1 ≤ s := Nat.le_sqrt.2 (show 1 * 1 ≤ n by omega); exact_mod_cast h
    have h4 : (4 : ℝ) * (2 : ℝ) ^ (2 * kPsi kη) ≤ nn := by
      have he : (2 : ℝ) ^ (2 * kPsi kη + 4) = 16 * (2 : ℝ) ^ (2 * kPsi kη) := by rw [pow_add]; norm_num; ring
      linarith [hnR, he, show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * kPsi kη) by positivity]
    have hsq : ((s : ℝ) + 1) ^ 2 ≤ ((1 / (2 : ℝ) ^ kPsi kη) * nn) ^ 2 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * kPsi kη) := by positivity
      have e : ((1 / (2 : ℝ) ^ kPsi kη) * nn) ^ 2 = nn ^ 2 / (2 : ℝ) ^ (2 * kPsi kη) := by
        rw [mul_pow, one_div_pow, ← pow_mul, mul_comm (kPsi kη) 2]; ring
      rw [e, le_div_iff₀ hpos]
      have hsq4 : ((s : ℝ) + 1) ^ 2 ≤ 4 * nn := by
        have hs_le : ((s : ℝ) + 1) ^ 2 ≤ (2 * (s : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith [hs1]) (by linarith [hs1]) 2
        have h4s : (2 * (s : ℝ)) ^ 2 = 4 * ((s : ℝ) * s) := by ring
        linarith only [hs_le, h4s, hs2]
      calc ((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * kPsi kη)
          ≤ (4 * nn) * (2 : ℝ) ^ (2 * kPsi kη) := mul_le_mul_of_nonneg_right hsq4 hpos.le
        _ = nn * ((4 : ℝ) * (2 : ℝ) ^ (2 * kPsi kη)) := by ring
        _ ≤ nn * nn := mul_le_mul_of_nonneg_left h4 hnpos.le
        _ = nn ^ 2 := by ring
    have hlin : (s : ℝ) + 1 ≤ (1 / (2 : ℝ) ^ kPsi kη) * nn := by
      have h0 : 0 ≤ (1 / (2 : ℝ) ^ kPsi kη) * nn := by positivity
      have h1 : 0 ≤ (s : ℝ) + 1 := by linarith
      exact (pow_le_pow_iff_left₀ h1 h0 two_ne_zero).mp hsq
    have hPeq : (P : ℝ) = nn * ((s : ℝ) + 1) := by simp only [P, nn]; push_cast; ring
    rw [hPeq]
    calc nn * ((s : ℝ) + 1) ≤ nn * ((1 / (2 : ℝ) ^ kPsi kη) * nn) := mul_le_mul_of_nonneg_left hlin hnpos.le
      _ = (1 / (2 : ℝ) ^ kPsi kη) * nn ^ 2 := by ring
  -- L0 + P ≤ n² / 2^(2 * kM + 3)
  have hLPsmall : ((L0 + P : ℕ) : ℝ) ≤ (1 / (2 : ℝ) ^ (2 * kMExp kη + 3)) * nn ^ 2 := by
    have h1 : (L0 : ℝ) ≤ max (P : ℝ) t := by exact_mod_cast le_rfl
    have h2 : (L0 : ℝ) + P ≤ (2 : ℝ) * (1 / (2 : ℝ) ^ kPsi kη) * nn ^ 2 := by
      have : (L0 : ℝ) ≤ (1 / (2 : ℝ) ^ kPsi kη) * nn ^ 2 := by
        have : L0 = P ∨ L0 = t := max_choice P t
        rcases this with h | h <;> rw [h]
        · exact hPsmall
        · exact ht
      linarith
    have h3 : (2 : ℝ) * (1 / (2 : ℝ) ^ kPsi kη) = 1 / (2 : ℝ) ^ (2 * kMExp kη + 3) := by
      unfold kPsi; rw [show (2 : ℝ) ^ (2 * kMExp kη + 4) = 2 * 2 ^ (2 * kMExp kη + 3) by rw [pow_succ']]; field_simp
    rw [Nat.cast_add]; rw [h3] at h2; exact h2
  -- X ≥ 2^(2 * kM + 3)
  have hLPpos : 0 < L0 + P := by
    have : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (by apply Nat.mul_ne_zero <;> omega)
    omega
  have hXge : 2 ^ (2 * kMExp kη + 3) ≤ X := by
    rw [Nat.le_div_iff_mul_le hLPpos]
    have h1 : ((2 ^ (2 * kMExp kη + 3) * (L0 + P) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hm := mul_le_mul_of_nonneg_left hLPsmall (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * kMExp kη + 3))
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm
      simpa only [Nat.cast_add, nn] using hm
    exact Nat.cast_le (α := ℝ).mp h1
  have hKge : kMExp kη + 1 ≤ K := by
    have := Nat.le_log_of_pow_le (by norm_num) hXge
    show kMExp kη + 1 ≤ max 1 (Nat.log 2 X / 2); omega
  -- e ≤ n / 2^ke
  have he_bd : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * nn := by
    have hKe : 2 ^ keExp kη ≤ K := by
      have : 2 ^ keExp kη + 2 ≤ kMExp kη := le_max_left _ _
      omega
    have h1 : ((2 ^ keExp kη * Su.e : ℕ) : ℝ) ≤ nn :=
      Nat.cast_le (α := ℝ).mpr (le_trans (Nat.mul_le_mul_right _ hKe) hSue)
    push_cast at h1
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  -- L ≤ n² / 2^(kM + 1)
  have hL_bd : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ (kMExp kη + 1)) * nn ^ 2 := by
    have hXne : X ≠ 0 := by have := Nat.one_le_pow (2 * kMExp kη + 3) 2 (by norm_num); omega
    have h4K : 2 ^ (2 * K) ≤ X := by
      have hKeq : K = Nat.log 2 X / 2 := by
        have := Nat.le_log_of_pow_le (by norm_num) hXge
        show max 1 (Nat.log 2 X / 2) = _; omega
      calc 2 ^ (2 * K) ≤ 2 ^ Nat.log 2 X := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ X := Nat.pow_log_le_self 2 hXne
    have hLsq : (Su.L : ℝ) * Su.L ≤ nn ^ 2 * ((L0 + P : ℕ) : ℝ) := by
      have h1 : Su.L * Su.L ≤ n ^ 2 * (L0 + P) := calc
        Su.L * Su.L ≤ (2 ^ K * (L0 + P)) * (2 ^ K * (L0 + P)) := Nat.mul_le_mul hSuL hSuL
        _ = 2 ^ (2 * K) * (L0 + P) * (L0 + P) := by ring
        _ ≤ X * (L0 + P) * (L0 + P) := by gcongr
        _ ≤ n ^ 2 * (L0 + P) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      have hc := Nat.cast_le (α := ℝ).mpr h1; push_cast at hc; simpa only [nn, Nat.cast_add] using hc
    have h3 : (Su.L : ℝ) * Su.L ≤ ((1 / (2 : ℝ) ^ (kMExp kη + 1)) * nn ^ 2) ^ 2 := by
      have e : (1 / (2 : ℝ) ^ (2 * kMExp kη + 3)) ≤ (1 / (2 : ℝ) ^ (kMExp kη + 1)) ^ 2 := by
        rw [one_div_pow, ← pow_mul, show (kMExp kη + 1) * 2 = 2 * kMExp kη + 2 by omega]
        exact inv_pow_le (by omega)
      calc (Su.L : ℝ) * Su.L ≤ nn ^ 2 * ((L0 + P : ℕ) : ℝ) := hLsq
        _ ≤ nn ^ 2 * ((1 / (2 : ℝ) ^ (2 * kMExp kη + 3)) * nn ^ 2) :=
            mul_le_mul_of_nonneg_left hLPsmall (sq_nonneg _)
        _ ≤ nn ^ 2 * ((1 / (2 : ℝ) ^ (kMExp kη + 1)) ^ 2 * nn ^ 2) := by gcongr
        _ = _ := by ring
    have hL0 : (0 : ℝ) ≤ Su.L := Nat.cast_nonneg _
    have hR0 : (0 : ℝ) ≤ (1 / (2 : ℝ) ^ (kMExp kη + 1)) * nn ^ 2 := by positivity
    exact (pow_le_pow_iff_left₀ hL0 hR0 two_ne_zero).mp (by simpa only [sq] using h3)
  have hP_bd : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ (kMExp kη + 1)) * nn ^ 2 := by
    rw [hSuP]
    exact hPsmall.trans (mul_le_mul_of_nonneg_right (inv_pow_le (by unfold kPsi; omega)) (sq_nonneg _))
  have hB_bd : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * nn ^ 2 := by
    have : (Su.B : ℝ) = Su.L + Su.P := by show ((Su.L + Su.P : ℕ) : ℝ) = _; push_cast; rfl
    rw [this]
    have e : (2 : ℝ) * (1 / (2 : ℝ) ^ (kMExp kη + 1)) = 1 / (2 : ℝ) ^ kMExp kη := by
      rw [pow_succ']; field_simp
    have hadd : (Su.L : ℝ) + Su.P ≤ (1 / (2 : ℝ) ^ (kMExp kη + 1)) * nn ^ 2 + (1 / (2 : ℝ) ^ (kMExp kη + 1)) * nn ^ 2 := add_le_add hL_bd hP_bd
    have he2 : 1 / (2 : ℝ) ^ (kMExp kη + 1) * nn ^ 2 + 1 / (2 : ℝ) ^ (kMExp kη + 1) * nn ^ 2 = (2 * (1 / (2 : ℝ) ^ (kMExp kη + 1))) * nn ^ 2 := by ring
    rw [he2, e] at hadd; exact hadd
  have hL_bd' : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * nn ^ 2 :=
    hL_bd.trans (mul_le_mul_of_nonneg_right (inv_pow_le (by omega)) (sq_nonneg _))
  have hP_bd' : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * nn ^ 2 :=
    hP_bd.trans (mul_le_mul_of_nonneg_right (inv_pow_le (by omega)) (sq_nonneg _))
  -- J
  set J := Nat.log 2 (n ^ 2 / Su.B) / 4
  have hBpos : 0 < Su.B := by
    show 0 < Su.L + Su.P; rw [hSuP]
    have : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (by apply Nat.mul_ne_zero <;> omega); omega
  have hYge : 2 ^ kMExp kη ≤ n ^ 2 / Su.B := by
    rw [Nat.le_div_iff_mul_le hBpos]
    have h1 : ((2 ^ kMExp kη * Su.B : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hm := mul_le_mul_of_nonneg_left hB_bd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ kMExp kη)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm
      exact hm
    exact Nat.cast_le (α := ℝ).mp h1
  have hJge : max (kJBExp kη) (2 ^ (2 * kηAExp kη + 9)) ≤ J := by
    have h1 : kMExp kη ≤ Nat.log 2 (n ^ 2 / Su.B) := Nat.le_log_of_pow_le (by norm_num) hYge
    have h2 : 4 * max (kJBExp kη) (2 ^ (2 * kηAExp kη + 9)) + 4 ≤ kMExp kη := le_max_right _ _
    omega
  have hJB_bd : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * nn ^ 2 := by
    have hYne : n ^ 2 / Su.B ≠ 0 := by have := Nat.one_le_pow (kMExp kη) 2 (by norm_num); omega
    have h16 : 16 ^ J * Su.B ≤ n ^ 2 := calc
      16 ^ J * Su.B = 2 ^ (4 * J) * Su.B := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ Nat.log 2 (n ^ 2 / Su.B) * Su.B := by gcongr; omega
      _ ≤ (n ^ 2 / Su.B) * Su.B := by gcongr; exact Nat.pow_log_le_self 2 hYne
      _ ≤ n ^ 2 := Nat.div_mul_le_self _ _
    have h16R : (16 : ℝ) ^ J * Su.B ≤ nn ^ 2 := by
      have hc := Nat.cast_le (α := ℝ).mpr h16; push_cast at hc; exact hc
    have hJ8 : (J : ℝ) ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (8 : ℝ) ^ J := by
      have h1 : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
      have h2 : (2 : ℝ) ^ kJBExp kη ≤ (4 : ℝ) ^ J := by
        calc (2 : ℝ) ^ kJBExp kη ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) ((le_max_left _ _).trans hJge)
          _ ≤ (4 : ℝ) ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
      have h3 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (4 : ℝ) ^ J := by
        rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact h2
      have h4 : (8 : ℝ) ^ J = 2 ^ J * 4 ^ J := by rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
      calc (J : ℝ) ≤ (2 : ℝ) ^ J := h1
        _ = (2 : ℝ) ^ J * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ J * ((1 / (2 : ℝ) ^ kJBExp kη) * (4 : ℝ) ^ J) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (1 / (2 : ℝ) ^ kJBExp kη) * (8 : ℝ) ^ J := by rw [h4]; ring
    calc (2 : ℝ) ^ J * J * Su.B ≤ 2 ^ J * ((1 / (2 : ℝ) ^ kJBExp kη) * 8 ^ J) * Su.B := by gcongr
      _ = (1 / (2 : ℝ) ^ kJBExp kη) * ((16 : ℝ) ^ J * Su.B) := by
          rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]; ring
      _ ≤ (1 / (2 : ℝ) ^ kJBExp kη) * nn ^ 2 := mul_le_mul_of_nonneg_left h16R (by positivity)
  refine ⟨Su, J, (le_max_right _ _).trans hSuL0, ?_, he_bd, hB_bd, hL_bd', hP_bd',
    (le_max_right _ _).trans hJge, hJB_bd⟩
  rw [hSuP]; exact hPbig

/-- Explicit slow-degree bound (Statement (2)) for a single automaton. -/
theorem deg2_explicit (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ) (S : Finset Q) {β β' : ℝ}
    (hβ0 : 0 < β) (hgap : (1 / (2 : ℝ) ^ (kεExp kη + 2)) ≤ β' - β)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (_hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (_hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q)
    (hS : ∀ w : List α, w.length ≤ ⌊β' * (Fintype.card Q : ℝ) ^ 2⌋₊ → (img δ S w).card = S.card) :
    ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      min (Su.m : ℝ) (2 * S.card) ≤
        (((img δ Su.R u).filter (fun z => z ≠ y ∧
          ¬ Mergeable δ (⌊β * (Fintype.card Q : ℝ) ^ 2⌋₊ + Su.P) y z)).card : ℝ) +
          (1 / (2 : ℝ) ^ kηAExp kη) * Fintype.card Q := by
  set n := Fintype.card Q
  set nn : ℝ := (n : ℝ)
  set η : ℝ := 1 / (2 : ℝ) ^ kηAExp kη
  set η2 : ℝ := η ^ 2 / 100
  set γ : ℝ := β' - β
  set t := ⌊β * nn ^ 2⌋₊
  set t' := ⌊β' * nn ^ 2⌋₊
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hgap
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    simp only [η]; rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by unfold kηAExp; omega)
  have hη20 : 0 < η2 := by positivity
  have hnR : (2 : ℝ) ^ (kηAExp kη + 10) ≤ nn := pow_two_cast_le hn
  have hnpos : (0 : ℝ) < nn := lt_of_lt_of_le (by positivity) hnR
  have hηn : 100 ≤ η * nn := by
    have : η * nn = nn / (2 : ℝ) ^ kηAExp kη := by simp only [η]; ring
    rw [this, le_div_iff₀ (by positivity)]
    have : (100 : ℝ) * 2 ^ kηAExp kη ≤ 2 ^ (kηAExp kη + 10) := by
      rw [pow_add]; nlinarith [show (0 : ℝ) ≤ 2 ^ kηAExp kη by positivity]
    linarith
  -- Room estimate
  have hPpos : 1 ≤ Su.P := by
    have h2n : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ 1) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn)
    have := Su.hP; omega
  have hBpos : 1 ≤ Su.B := by show 1 ≤ Su.L + Su.P; omega
  have hJ2 : 2 ≤ J := by
    have : 2 ≤ 2 ^ (2 * kηAExp kη + 9) := Nat.le_self_pow (by omega) 2; omega
  have hJpos : 1 ≤ J := by omega
  have hJBle : (J : ℝ) * Su.B ≤ (η / 40) * γ / 8 * nn ^ 2 := by
    have h2J : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
    have h1 : (J : ℝ) * Su.B ≤ 2 ^ J * J * Su.B := by
      have := mul_le_mul_of_nonneg_right h2J (by positivity : (0 : ℝ) ≤ (J : ℝ) * Su.B); linarith
    have h2 : (1 / (2 : ℝ) ^ kJBExp kη) ≤ (η / 40) * γ / 8 := by
      have hηg : (1 / (2 : ℝ) ^ kηAExp kη) * (1 / (2 : ℝ) ^ (kεExp kη + 2)) / 512 =
          1 / (2 : ℝ) ^ kJBExp kη := by
        unfold kJBExp
        have heq : kηAExp kη + kεExp kη + 11 = kηAExp kη + kεExp kη + 11 := rfl
        have h512 : (512 : ℝ) = 2 ^ 9 := by norm_num
        have hp : (2 : ℝ) ^ (kηAExp kη + kεExp kη + 11) = (2 : ℝ) ^ kηAExp kη * (2 : ℝ) ^ (kεExp kη + 2) * 512 := by
          rw [show kηAExp kη + kεExp kη + 11 = kηAExp kη + (kεExp kη + 2) + 9 by omega, pow_add, pow_add, ← h512]
        rw [hp]; field_simp
      rw [← hηg]
      have : (η / 40) * γ / 8 = η * γ / 320 := by ring
      rw [this]
      have h320 : η * (1 / (2 : ℝ) ^ (kεExp kη + 2)) / 512 ≤ η * γ / 320 := by
        have := mul_le_mul_of_nonneg_left hgap hη0.le
        have hpos : 0 ≤ η * (1 / (2 : ℝ) ^ (kεExp kη + 2)) := by positivity
        linarith
      exact h320
    calc (J : ℝ) * Su.B ≤ 2 ^ J * J * Su.B := h1
      _ ≤ (1 / (2 : ℝ) ^ kJBExp kη) * nn ^ 2 := hJB
      _ ≤ (η / 40) * γ / 8 * nn ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hBγ : (Su.B : ℝ) ≤ γ / 16 * nn ^ 2 := by
    have h1 : kεExp kη + 6 ≤ kMExp kη := by
      have : kJBExp kη ≤ kMExp kη := le_trans (by omega) (le_max_right _ _)
      unfold kJBExp at this; omega
    exact hB.trans (mul_le_mul_of_nonneg_right (by
      calc (1 / (2 : ℝ) ^ kMExp kη) ≤ 1 / (2 : ℝ) ^ (kεExp kη + 6) := inv_pow_le h1
        _ = (1 / (2 : ℝ) ^ (kεExp kη + 2)) / 16 := by rw [show kεExp kη + 6 = (kεExp kη + 2) + 4 by omega, pow_add]; norm_num; ring
        _ ≤ γ / 16 := by linarith) (sq_nonneg _))
  have hLγ : (Su.L : ℝ) ≤ γ / 16 * nn ^ 2 := by
    have h1 : (Su.L : ℝ) ≤ (Su.B : ℝ) := Nat.cast_le.mpr (Nat.le_add_right Su.L Su.P)
    linarith
  have hPγ : (Su.P : ℝ) ≤ γ / 16 * nn ^ 2 := by
    have h1 : (Su.P : ℝ) ≤ (Su.B : ℝ) := by show (Su.P : ℝ) ≤ ((Su.L + Su.P : ℕ) : ℝ); push_cast; linarith [Nat.cast_nonneg (α := ℝ) Su.L]
    linarith
  have hγn2 : 4 ≤ γ * nn ^ 2 := by
    have h1 : (2 : ℝ) ^ (kεExp kη + 4) ≤ nn ^ 2 := by
      have : kεExp kη + 4 ≤ kηAExp kη + 10 := by unfold kηAExp; omega
      have h2 := le_trans (pow_le_pow_right₀ (by norm_num) this) hnR
      nlinarith
    have heq4 : (1 / (2 : ℝ) ^ (kεExp kη + 2)) * (2 : ℝ) ^ (kεExp kη + 4) = 4 :=
      calc (1 / (2 : ℝ) ^ (kεExp kη + 2)) * (2 : ℝ) ^ (kεExp kη + 4)
          = (1 / (2 : ℝ) ^ (kεExp kη + 2)) * ((2 : ℝ) ^ (kεExp kη + 2) * 4) := by
              rw [show kεExp kη + 4 = (kεExp kη + 2) + 2 by omega, pow_add]; norm_num; ring
        _ = 4 := by field_simp
    have hmul := mul_le_mul_of_nonneg_right hgap (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (kεExp kη + 4))
    have hmul2 := mul_le_mul_of_nonneg_left h1 hγ0.le
    linarith
  have ht_le : (t : ℝ) ≤ β * nn ^ 2 := Nat.floor_le (by positivity)
  have ht'_ge : β' * nn ^ 2 - 1 < (t' : ℝ) := Nat.sub_one_lt_floor _
  have hGR : γ * nn ^ 2 / 2 ≤ (t' : ℝ) - Su.L - (t + 2 * Su.P + Su.B) := by nlinarith
  have hGnat : t + 2 * Su.P + Su.B + Su.L ≤ t' := by
    have : ((t + 2 * Su.P + Su.B + Su.L : ℕ) : ℝ) ≤ t' := by push_cast; nlinarith
    exact_mod_cast this
  set G := t' - Su.L - (t + 2 * Su.P + Su.B)
  have hGeq : (G : ℝ) = t' - Su.L - (t + 2 * Su.P + Su.B) := by
    have h1 : Su.L + (t + 2 * Su.P + Su.B) ≤ t' := by omega
    show ((t' - Su.L - (t + 2 * Su.P + Su.B) : ℕ) : ℝ) = _
    push_cast [Nat.sub_sub, Nat.cast_sub h1]; ring
  set Nint := G / (J * Su.B)
  have hJBpos : 0 < J * Su.B := Nat.mul_pos hJpos hBpos
  have hJBR : (0 : ℝ) < J * Su.B := by positivity
  have hdiv1 : Nint * (J * Su.B) ≤ G := Nat.div_mul_le_self _ _
  have hdiv2R : (G : ℝ) < ((Nint : ℝ) + 1) * (J * Su.B) := by
    have : G < (Nint + 1) * (J * Su.B) := by rw [mul_comm]; exact Nat.lt_mul_div_succ G hJBpos
    exact_mod_cast this
  have hJBle' : (J : ℝ) * Su.B ≤ γ / 8 * nn ^ 2 := by
    have : η / 40 ≤ 1 := by linarith
    nlinarith
  have hNJB : 3 * γ * nn ^ 2 / 8 < (Nint : ℝ) * (J * Su.B) := by nlinarith
  have hNint1 : 1 ≤ Nint := by
    by_contra h0; push Not at h0; rw [Nat.lt_one_iff.1 h0] at hNJB; simp at hNJB; nlinarith
  have hroom : t + 2 * Su.P + Su.B + Nint * (J * Su.B) + Su.L ≤ t' := by
    generalize Nint * (J * Su.B) = X at hdiv1 ⊢; omega
  have hratio : (2 : ℝ) ^ J * nn / Nint ≤ η / 40 * nn := by
    have h1 : (2 : ℝ) ^ J * (J * Su.B) ≤ (η / 40) * (Nint * (J * Su.B)) := by
      have : (2 : ℝ) ^ J * (J * Su.B) = 2 ^ J * J * Su.B := by ring
      rw [this]
      calc (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * nn ^ 2 := hJB
        _ ≤ (η / 40) * γ / 8 * nn ^ 2 := by
          have : (1 / (2 : ℝ) ^ kJBExp kη) ≤ (η / 40) * γ / 8 := by
            have hηg : (1 / (2 : ℝ) ^ kηAExp kη) * (1 / (2 : ℝ) ^ (kεExp kη + 2)) / 512 = 1 / (2 : ℝ) ^ kJBExp kη := by
              unfold kJBExp
              rw [show (2 : ℝ) ^ (kηAExp kη + kεExp kη + 11) = 2 ^ kηAExp kη * 2 ^ (kεExp kη + 2) * 512 by
                rw [show kηAExp kη + kεExp kη + 11 = kηAExp kη + (kεExp kη + 2) + 9 by omega, pow_add, pow_add]; norm_num]
              field_simp
            rw [← hηg]; have hm := mul_le_mul_of_nonneg_left hgap hη0.le; linarith [show 0 ≤ η * (1 / (2 : ℝ) ^ (kεExp kη + 2)) by positivity]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ ≤ (η / 40) * (3 * γ * nn ^ 2 / 8) := by nlinarith
        _ ≤ (η / 40) * (Nint * (J * Su.B)) := mul_le_mul_of_nonneg_left hNJB.le (by positivity)
    have h2 : (2 : ℝ) ^ J ≤ (η / 40) * Nint := le_of_mul_le_mul_right (by linarith) hJBR
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNint1)]
    have hm := mul_le_mul_of_nonneg_right h2 hnpos.le
    linarith only [hm]
  -- Now run slow_degree
  intro u hu y hy
  set mm := min Su.m (2 * S.card)
  have hmmR : (mm : ℝ) = min (Su.m : ℝ) (2 * S.card) := by simp only [mm]; push_cast; rfl
  rw [← hmmR]
  by_cases hsmall : (mm : ℝ) ≤ η * nn
  · linarith [Nat.cast_nonneg (α := ℝ) (((img δ Su.R u).filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card)]
  push Not at hsmall
  have heR : (Su.e : ℝ) ≤ η2 * nn := by
    have : (1 / (2 : ℝ) ^ keExp kη) ≤ η2 := by
      simp only [η2, η, keExp]
      rw [one_div_pow, ← pow_mul, mul_comm (kηAExp kη) 2]
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      rw [pow_add]; norm_num
    exact he.trans (mul_le_mul_of_nonneg_right this hnpos.le)
  have he' : (Su.e : ℝ) ≤ η / 100 * nn := by
    have : η2 ≤ η / 100 := by simp only [η2]; nlinarith
    nlinarith
  set E := ⌊η / 2 * nn⌋₊
  have hE1 : η / 2 * nn - 1 < (E : ℝ) := Nat.sub_one_lt_floor _
  have hE2 : (E : ℝ) ≤ η / 2 * nn := Nat.floor_le (by positivity)
  have hEle : 2 * Su.e ≤ E := by exact_mod_cast (show (2 * Su.e : ℝ) ≤ E by linarith)
  have hmmE : E ≤ mm := by exact_mod_cast (show (E : ℝ) ≤ mm by linarith)
  set M := mm + 2 * Su.e - E
  have hMm : M ≤ Su.m := by have := min_le_left Su.m (2 * S.card); omega
  set Dthr := Su.m + Su.e - M
  have hMeq : Su.m + Su.e - Dthr = M := by omega
  have hMR : (M : ℝ) = mm + 2 * Su.e - E := by
    simp only [M]; push_cast [Nat.cast_sub (show E ≤ mm + 2 * Su.e by omega)]; ring
  have hJbound : 2 / ((J : ℝ) - 1) ≤ η2 := by
    have hJR : (2 : ℝ) ^ (2 * kηAExp kη + 9) ≤ J := pow_two_cast_le hJ
    have h2J : (2 : ℝ) ≤ J := Nat.cast_le.mpr hJ2
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) - 1 := by linarith only [h2J]
    rw [div_le_iff₀ (by linarith only [hJ1])]
    have hinv : 2 / η2 ≤ (2 : ℝ) ^ (2 * kηAExp kη + 8) := by
      simp only [η2, η]
      rw [div_div_eq_mul_div, one_div_pow, div_div_eq_mul_div, div_one, ← pow_mul,
        mul_comm (kηAExp kη) 2, pow_add]
      norm_num; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * kηAExp kη) by positivity]
    have hJsub : (2 : ℝ) ^ (2 * kηAExp kη + 8) ≤ (J : ℝ) - 1 := by
      rw [show (2 : ℝ) ^ (2 * kηAExp kη + 9) = 2 * (2 : ℝ) ^ (2 * kηAExp kη + 8) by rw [pow_succ']] at hJR
      have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * kηAExp kη + 8) := one_le_pow₀ (by norm_num)
      linarith only [hJR, h1p]
    have h2 : (2 : ℝ) = η2 * (2 / η2) := by field_simp
    have hm := mul_le_mul_of_nonneg_left (hinv.trans hJsub) hη20.le
    linarith only [h2, hm]
  have hdeg := Su.slow_degree hsc hsync S t t' J Nint Dthr hS hroom hNint1 hJ2
  rw [hMeq] at hdeg
  have hSm : (mm : ℝ) ≤ 2 * S.card := by rw [hmmR]; exact min_le_right _ _
  have hmmm : (mm : ℝ) ≤ Su.m := by rw [hmmR]; exact min_le_left _ _
  have hmn : (Su.m : ℝ) ≤ nn := Nat.cast_le.mpr Su.m_le_card
  have hX : 2 * nn / ((J : ℝ) - 1) ≤ η2 * nn := by
    have : 2 * nn / ((J : ℝ) - 1) = 2 / ((J : ℝ) - 1) * nn := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hJbound hnpos.le
  have hη2η : η2 * nn ≤ η / 100 * nn := by
    have hsq : η ^ 2 ≤ η := by nlinarith only [hη0, hη1]
    have : η2 ≤ η / 100 := by simp only [η2]; linarith only [hsq]
    exact mul_le_mul_of_nonneg_right this hnpos.le
  have h1η : (1 : ℝ) ≤ η / 100 * nn := by linarith only [hηn]
  have hdiff_M : 2 * η / 5 * nn + η / 40 * nn ≤ (E : ℝ) - 2 * (Su.e : ℝ) := by
    have hE' : η / 2 * nn - 1 ≤ (E : ℝ) := hE1.le
    have h2e : 2 * (Su.e : ℝ) ≤ 2 * (η / 100 * nn) := mul_le_mul_of_nonneg_left he' (by norm_num)
    have hη_nn : 0 ≤ η * nn := mul_nonneg hη0.le hnpos.le
    linarith only [hE', h2e, h1η, hη_nn]
  have hblow : 2 * η / 5 * nn ≤ 2 * (S.card : ℝ) - M - 2 ^ J * nn / Nint := by
    rw [hMR]
    linarith only [hSm, hdiff_M, hratio]
  have hmM : 2 * η / 5 * nn ≤ (Su.m : ℝ) - M := by
    rw [hMR]
    have hη_nn : 0 ≤ η * nn := mul_nonneg hη0.le hnpos.le
    linarith only [hmmm, hdiff_M, hη_nn]
  have hC1 : 8 * (Su.e : ℝ) + 2 * nn / ((J : ℝ) - 1) <
      2 * (S.card : ℝ) - M - 2 ^ J * nn / Nint := by
    have hη_pos_nn : 0 < η * nn := mul_pos hη0 hnpos
    have h8 : 8 * (Su.e : ℝ) ≤ 8 * (η / 100 * nn) := by linarith only [heR, hη2η]
    have hX' : 2 * nn / ((J : ℝ) - 1) ≤ η / 100 * nn := hX.trans hη2η
    have hsum : 8 * (Su.e : ℝ) + 2 * nn / ((J : ℝ) - 1) ≤ 9 / 100 * (η * nn) := by
      linarith only [h8, hX']
    have hlt_rhs : 9 / 100 * (η * nn) < 2 * η / 5 * nn := by linarith only [hη_pos_nn]
    exact (hsum.trans_lt hlt_rhs).trans_le hblow
  have hC3 : 4 * (Su.e : ℝ) * Su.m + 2 * nn / ((J : ℝ) - 1) * M <
      (2 * (S.card : ℝ) - M - 2 ^ J * nn / Nint) * ((Su.m : ℝ) - M) := by
    have hMn : (M : ℝ) ≤ nn := Nat.cast_le.mpr (le_trans hMm Su.m_le_card)
    have l1 : 4 * (Su.e : ℝ) * Su.m ≤ 4 * (η2 * nn) * nn :=
      calc 4 * (Su.e : ℝ) * Su.m ≤ 4 * (η2 * nn) * Su.m := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heR (by norm_num)) (Nat.cast_nonneg _)
        _ ≤ 4 * (η2 * nn) * nn := by
            exact mul_le_mul_of_nonneg_left hmn (by positivity)
    have l2 : 2 * nn / ((J : ℝ) - 1) * M ≤ η2 * nn * nn := by
      have h2J : (2 : ℝ) ≤ J := Nat.cast_le.mpr hJ2
      have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by linarith only [h2J]
      calc 2 * nn / ((J : ℝ) - 1) * M ≤ 2 * nn / ((J : ℝ) - 1) * nn :=
            mul_le_mul_of_nonneg_left hMn (by positivity)
        _ ≤ η2 * nn * nn := mul_le_mul_of_nonneg_right hX hnpos.le
    have hblow0 : 0 ≤ 2 * (S.card : ℝ) - M - 2 ^ J * nn / Nint := le_trans (by positivity) hblow
    have hmM0 : 0 ≤ 2 * η / 5 * nn := by positivity
    have r1 : (2 * η / 5 * nn) * (2 * η / 5 * nn) ≤
        (2 * (S.card : ℝ) - M - 2 ^ J * nn / Nint) * ((Su.m : ℝ) - M) :=
      mul_le_mul hblow hmM hmM0 hblow0
    have hcmp : 4 * (η2 * nn) * nn + η2 * nn * nn < (2 * η / 5 * nn) * (2 * η / 5 * nn) := by
      have hpos : 0 < η ^ 2 * nn ^ 2 := mul_pos (sq_pos_of_pos hη0) (sq_pos_of_pos hnpos)
      have heq1 : 4 * (η2 * nn) * nn + η2 * nn * nn = (5 / 100 : ℝ) * (η ^ 2 * nn ^ 2) := by
        simp only [η2]; ring
      have heq2 : (2 * η / 5 * nn) * (2 * η / 5 * nn) = (16 / 100 : ℝ) * (η ^ 2 * nn ^ 2) := by ring
      rw [heq1, heq2]
      exact mul_lt_mul_of_pos_right (by norm_num) hpos
    exact ((add_le_add l1 l2).trans_lt hcmp).trans_le r1
  have hlt := hdeg hC1 hC3 u hu y hy
  have hc := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
  have hY := Su.Ru_loss u hu
  have hfin : mm ≤ ((img δ Su.R u).filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card + E := by omega
  have hfinR : (mm : ℝ) ≤ (((img δ Su.R u).filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card : ℝ) + E := by
    exact_mod_cast hfin
  have hη_nn : 0 ≤ η * nn := mul_nonneg hη0.le hnpos.le
  linarith only [hfinR, hE2, hη_nn]

end SetupAndTau

/-! ### Explicit Case A (generalized to `x₀ = max(c, 1 - 2s)`), Case B, and step bound -/

section CaseAB

open Classical

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

open Classical in
/-- Dyadic spectral-classes lemma: for any `adj`, produces a coloring `Finset Q → Fin (2 ^ kK)`
such that same-color sets differ by at most `n² / 2 ^ kξ` in L1 degree. -/
lemma spectral_classes_dyadic (kξ kK : ℕ) (hkK : (kξ + 3) * 2 ^ (2 * kξ + 2) ≤ kK)
    (adj : Q → Q → Prop) (hsymm : ∀ x y, adj x y ↔ adj y x) :
    ∃ cls : Finset Q → Fin (2 ^ kK),
      ∀ X Y : Finset Q, cls X = cls Y →
        ∑ y : Q, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| ≤
          (1 / (2 : ℝ) ^ kξ) * (Fintype.card Q : ℝ) ^ 2 := by
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  by_cases hn0 : n = 0
  · refine ⟨fun _ => ⟨0, Nat.two_pow_pos kK⟩, fun X Y _ => ?_⟩
    have : IsEmpty Q := Fintype.card_eq_zero_iff.mp hn0
    have hsum0 : ∑ y : Q, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| = 0 := by simp
    rw [hsum0]; positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  set ξ : ℝ := 1 / (2 : ℝ) ^ kξ
  have hξ0 : 0 < ξ := by positivity
  have hζ_eq : ξ / 2 = 1 / (2 : ℝ) ^ (kξ + 1) := by
    simp only [ξ]; rw [pow_succ]; ring
  have hK_bd : (2 * ⌈1 / (ξ / 2)⌉₊ + 1) ^ ⌊1 / (ξ / 2) ^ 2⌋₊ ≤ 2 ^ kK := by
    have hceil : ⌈1 / (ξ / 2)⌉₊ = 2 ^ (kξ + 1) := by
      rw [hζ_eq, one_div_one_div]; exact_mod_cast Nat.ceil_natCast (2 ^ (kξ + 1))
    have hfl : ⌊1 / (ξ / 2) ^ 2⌋₊ = 2 ^ (2 * kξ + 2) := by
      have hval : 1 / (ξ / 2) ^ 2 = ((2 ^ (2 * kξ + 2) : ℕ) : ℝ) := by
        rw [hζ_eq, one_div_pow, one_div_one_div, ← pow_mul, show (kξ + 1) * 2 = 2 * kξ + 2 by omega]
        push_cast; rfl
      rw [hval, Nat.floor_natCast]
    rw [hceil, hfl]
    have hbase : 2 * 2 ^ (kξ + 1) + 1 ≤ 2 ^ (kξ + 3) := by
      rw [show 2 ^ (kξ + 3) = 4 * 2 ^ (kξ + 1) by rw [pow_add]; ring]
      have := Nat.one_le_pow (kξ + 1) 2 (by norm_num); omega
    calc (2 * 2 ^ (kξ + 1) + 1) ^ 2 ^ (2 * kξ + 2)
        ≤ (2 ^ (kξ + 3)) ^ 2 ^ (2 * kξ + 2) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((kξ + 3) * 2 ^ (2 * kξ + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ kK := Nat.pow_le_pow_right (by norm_num) hkK
  set ζ := ξ / 2
  have hζ : 0 < ζ := by positivity
  set B := ⌈1 / ζ⌉₊
  set m := 2 * B + 1
  set R := ⌊1 / ζ ^ 2⌋₊
  let A : Q → Q → ℝ := fun y x => if adj y x then 1 else 0
  have hA : ∀ x y, A x y = A y x := fun x y => by simp only [A, hsymm x y]
  have hA1 : ∀ x y, A x y ^ 2 ≤ 1 := fun x y => by simp only [A]; split_ifs <;> norm_num
  obtain ⟨u, lam, ha, hb, hc⟩ := spectral_data A hA
  have hlam : ∑ i, lam i ^ 2 ≤ N ^ 2 := sum_lam_sq_le A u lam ha hb hc hA1
  let χ : Finset Q → Q → ℝ := fun X x => if x ∈ X then 1 else 0
  let cf : Q → Finset Q → ℝ := fun i X => ∑ x, u i x * χ X x
  have hcabs : ∀ i X, |cf i X| ≤ Real.sqrt N := fun i X => Real.abs_le_sqrt <| calc
    cf i X ^ 2 ≤ ∑ j, cf j X ^ 2 := Finset.single_le_sum (f := fun j => cf j X ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    _ = ∑ x, χ X x ^ 2 := hb (χ X)
    _ ≤ ∑ _x : Q, (1 : ℝ) := by gcongr with x _; simp only [χ]; split_ifs <;> norm_num
    _ = N := by simp [N, n]
  let Lset : Finset Q := univ.filter (fun i => ζ * N < |lam i|)
  have hLR : Lset.card ≤ R := by
    apply Nat.le_floor
    have h1 : (Lset.card : ℝ) * (ζ * N) ^ 2 ≤ ∑ i ∈ Lset, lam i ^ 2 := by
      simpa [nsmul_eq_mul, sq_abs] using Finset.card_nsmul_le_sum Lset (fun i => lam i ^ 2) ((ζ * N) ^ 2)
        (fun i hi => by
          have := (mem_filter.mp hi).2
          simpa [sq_abs] using pow_le_pow_left₀ (by positivity) this.le 2)
    have h2 : ∑ i ∈ Lset, lam i ^ 2 ≤ N ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hlam
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by nlinarith : (Lset.card : ℝ) * ζ ^ 2 * N ^ 2 ≤ 1 * N ^ 2) (by positivity)
  set sqN : ℝ := Real.sqrt N
  have hsqpos : 0 < sqN := Real.sqrt_pos.mpr hNpos
  let tf : Q → Finset Q → ℝ := fun i X => cf i X / (ζ * sqN) + B
  let kf : Q → Finset Q → ℕ := fun i X => ⌊tf i X⌋₊
  have ht : ∀ i X, 0 ≤ tf i X ∧ tf i X ≤ 2 * B := fun i X => by
    have h1 := hcabs i X; have hB : 1 / ζ ≤ (B : ℝ) := Nat.le_ceil _
    have h2 : |cf i X / (ζ * sqN)| ≤ 1 / ζ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < ζ * sqN), div_le_div_iff₀ (by positivity) hζ]; nlinarith
    obtain ⟨h3, h4⟩ := abs_le.mp h2; constructor <;> simp only [tf] <;> linarith
  have hk : ∀ i X, kf i X < m := fun i X => by
    have : kf i X ≤ 2 * B := by exact_mod_cast (Nat.floor_le (ht i X).1).trans (ht i X).2
    omega
  let τ : Finset Q → Q → ℕ := fun X q => if q ∈ Lset then kf q X else 0
  let emb : (Lset → Fin m) → (Q → ℕ) := fun g q => if h : q ∈ Lset then (g ⟨q, h⟩ : ℕ) else 0
  let T : Finset (Q → ℕ) := univ.image emb
  have hT : T.card ≤ 2 ^ kK := calc
    T.card ≤ (univ : Finset (Lset → Fin m)).card := card_image_le
    _ = m ^ Lset.card := by simp
    _ ≤ m ^ R := Nat.pow_le_pow_right (by omega) hLR
    _ ≤ 2 ^ kK := hK_bd
  have hτT : ∀ X, τ X ∈ T := fun X => mem_image.mpr
    ⟨fun i => ⟨kf i.1 X, hk i.1 X⟩, mem_univ _, by funext q; simp only [emb, τ]; split_ifs <;> rfl⟩
  obtain ⟨cls, hcls⟩ := exists_fin_cls τ T hτT (2 ^ kK) hT
  refine ⟨cls, fun X Y hXY => ?_⟩
  have hτXY := hcls X Y hXY
  have hclose : ∀ i ∈ Lset, (cf i X - cf i Y) ^ 2 ≤ ζ ^ 2 * N := fun i hi => by
    have hkXY : kf i X = kf i Y := by simpa [τ, hi] using congrFun hτXY i
    have hk' : (⌊tf i X⌋₊ : ℝ) = ⌊tf i Y⌋₊ := by exact_mod_cast hkXY
    have hdiff : |tf i X - tf i Y| < 1 := by
      rw [abs_lt]; constructor <;> linarith [Nat.floor_le (ht i X).1, Nat.lt_floor_add_one (tf i X),
        Nat.floor_le (ht i Y).1, Nat.lt_floor_add_one (tf i Y)]
    rw [show tf i X - tf i Y = (cf i X - cf i Y) / (ζ * sqN) by simp only [tf]; ring,
      abs_div, abs_of_pos (by positivity : 0 < ζ * sqN), div_lt_one (by positivity)] at hdiff
    calc (cf i X - cf i Y) ^ 2 = |cf i X - cf i Y| ^ 2 := (sq_abs _).symm
      _ ≤ (ζ * sqN) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
      _ = ζ ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hNpos.le]
  let w : Q → ℝ := fun x => χ X x - χ Y x
  have hcard : ∀ (Z : Finset Q) (y : Q), ((Z.filter (adj y)).card : ℝ) = ∑ x, A y x * χ Z x := fun Z y => by
    have e : ∀ x, A y x * χ Z x = if x ∈ Z.filter (adj y) then 1 else 0 := fun x => by
      simp only [A, χ, mem_filter]; split_ifs <;> simp_all
    simp only [e, sum_boole, Nat.cast_inj]; congr 1; ext x; simp
  have hd : ∀ y, ((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ) = ∑ x, A y x * w x := fun y => by
    rw [hcard X y, hcard Y y, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by simp only [w]; ring
  have hw : ∑ x, w x ^ 2 ≤ N := calc
    ∑ x, w x ^ 2 ≤ ∑ _x : Q, (1 : ℝ) := by gcongr with x _; simp only [w, χ]; split_ifs <;> norm_num
    _ = N := by simp [N, n]
  have hcw : ∀ i, ∑ x, u i x * w x = cf i X - cf i Y := fun i => by simp only [w, cf, mul_sub, sum_sub_distrib]
  have hL2 : ∑ y, (∑ x, A y x * w x) ^ 2 ≤ 2 * ζ ^ 2 * N ^ 3 := by
    rw [sum_sq_mul A u lam hA ha hb w]
    calc ∑ i, lam i ^ 2 * (∑ x, u i x * w x) ^ 2
        ≤ ∑ i, (ζ ^ 2 * N ^ 2 * (∑ x, u i x * w x) ^ 2 + ζ ^ 2 * N * lam i ^ 2) := by
          refine sum_le_sum fun i _ => ?_; rw [hcw i]
          by_cases hi : i ∈ Lset
          · nlinarith [mul_le_mul_of_nonneg_left (hclose i hi) (sq_nonneg (lam i)),
              show 0 ≤ ζ ^ 2 * N ^ 2 * (cf i X - cf i Y) ^ 2 by positivity]
          · have hle : |lam i| ≤ ζ * N := not_lt.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))
            have h1 : lam i ^ 2 ≤ (ζ * N) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (cf i X - cf i Y)),
              show 0 ≤ ζ ^ 2 * N * lam i ^ 2 by positivity]
      _ = ζ ^ 2 * N ^ 2 * ∑ i, (∑ x, u i x * w x) ^ 2 + ζ ^ 2 * N * ∑ i, lam i ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ζ ^ 2 * N ^ 2 * N + ζ ^ 2 * N * N ^ 2 := by
          rw [hb w]; exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
            (mul_le_mul_of_nonneg_left hlam (by positivity))
      _ = 2 * ζ ^ 2 * N ^ 3 := by ring
  have hCS : (∑ y, |∑ x, A y x * w x|) ^ 2 ≤ N * ∑ y, (∑ x, A y x * w x) ^ 2 := by
    simpa [N, sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun y => |∑ x, A y x * w x|)
  have hfin : (∑ y, |∑ x, A y x * w x|) ^ 2 ≤ (ξ * N ^ 2) ^ 2 := calc
    (∑ y, |∑ x, A y x * w x|) ^ 2 ≤ N * (2 * ζ ^ 2 * N ^ 3) := hCS.trans (mul_le_mul_of_nonneg_left hL2 hNpos.le)
    _ = ξ ^ 2 / 2 * N ^ 4 := by simp only [ζ]; ring
    _ ≤ (ξ * N ^ 2) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg ξ) (pow_nonneg hNpos.le 4)]
  have hfin' := (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity) two_ne_zero).mp hfin
  simpa [hd] using hfin'

open Classical in
/-- Explicit Case A: works whenever `Su.m - 2 * |S| ≤ 4 * η * n` (covers both `2s ≥ 1 - c`
and the near-threshold strip `0 < 1 - c - 2s ≤ 4 * η`). -/
theorem caseA_explicit (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ) (S : Finset Q) {β β' : ℝ}
    (hβ0 : 0 < β) (hgap : (1 / (2 : ℝ) ^ (kεExp kη + 2)) ≤ β' - β)
    (hs : (1 / (2 : ℝ) ^ kεExp kη) ≤ (S.card : ℝ) / Fintype.card Q)
    (hstrip : (Su.m : ℝ) - 2 * (S.card : ℝ) ≤ 4 * (1 / (2 : ℝ) ^ kηAExp kη) * Fintype.card Q)
    (hβ : (max (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q)
      (1 - 2 * ((S.card : ℝ) / Fintype.card Q))) ^ 2 + (1 / (2 : ℝ) ^ (kεExp kη + 1)) ≤ 2 * β)
    (hPbig : (2 : ℝ) ^ kKExp kη * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q)
    (hS : ∀ w : List α, w.length ≤ ⌊β' * (Fintype.card Q : ℝ) ^ 2⌋₊ → (img δ S w).card = S.card) :
    False := by
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  set c : ℝ := ((n - Su.m : ℕ) : ℝ) / N
  set s : ℝ := (S.card : ℝ) / N
  set x0 : ℝ := max c (1 - 2 * s)
  set ε : ℝ := 1 / (2 : ℝ) ^ (kεExp kη + 1)
  set ε0 : ℝ := 1 / (2 : ℝ) ^ kε0Exp kη
  set ξ : ℝ := 1 / (2 : ℝ) ^ kξExp kη
  set η : ℝ := 1 / (2 : ℝ) ^ kηAExp kη
  have hε0_pos : 0 < ε0 := by positivity
  have hε_pos : 0 < ε := by positivity
  have hη_pos : 0 < η := by positivity
  have hnR : (2 : ℝ) ^ (kηAExp kη + 10) ≤ N := pow_two_cast_le hn
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hnR
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ (by norm_num)) hnR
  have hξ_eq : ξ = ε0 ^ 2 / 16 := by
    simp only [ξ, ε0, kξExp]
    rw [one_div_pow, ← pow_mul, mul_comm (kε0Exp kη) 2, pow_add]; norm_num; ring
  have hε0_eq : ε0 = ε / 16 := by
    simp only [ε0, ε, kε0Exp]
    rw [show kεExp kη + 5 = (kεExp kη + 1) + 4 by omega, pow_add]; norm_num; ring
  have hε0_s : ε0 ≤ s / 4 := by
    have h1 : ε0 ≤ (1 / (2 : ℝ) ^ kεExp kη) / 4 := by
      simp only [ε0, kε0Exp]
      rw [show kεExp kη + 5 = (kεExp kη + 2) + 3 by omega, pow_add]
      have h2 : (1 : ℝ) / (2 : ℝ) ^ kεExp kη / 4 = 1 / (2 : ℝ) ^ (kεExp kη + 2) := by
        rw [pow_add]; norm_num; ring
      rw [h2]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (kεExp kη + 2) by positivity])
    linarith
  have hε0_1 : ε0 ≤ 1 := by simp only [ε0]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hx0_0 : 0 ≤ x0 := le_trans (by positivity : (0 : ℝ) ≤ c) (le_max_left _ _)
  have hx0_1 : x0 ≤ 1 := max_le (by
    rw [div_le_one hNpos]; exact Nat.cast_le.mpr (Nat.sub_le n Su.m)) (by linarith [show 0 ≤ s by positivity])
  have hηε0 : η ≤ ε0 / 64 := by
    simp only [η, ε0]; rw [div_div]
    calc (1 : ℝ) / 2 ^ kηAExp kη ≤ 1 / 2 ^ (kε0Exp kη + 6) := inv_pow_le (by unfold kηAExp kε0Exp; omega)
      _ = 1 / (2 ^ kε0Exp kη * 64) := by rw [pow_add]; norm_num
  have hηN : 1024 ≤ η * N := by
    have : η * N = N / (2 : ℝ) ^ kηAExp kη := by simp only [η]; ring
    rw [this, le_div_iff₀ (by positivity)]
    have : (1024 : ℝ) * 2 ^ kηAExp kη ≤ 2 ^ (kηAExp kη + 10) := by rw [pow_add]; nlinarith [show (0 : ℝ) ≤ 2 ^ kηAExp kη by positivity]
    linarith
  have hηN2 : η * N ≤ ε0 * N / 64 := by nlinarith
  have hε0N : 1024 ≤ ε0 * N := by linarith
  have hdk := deg2_explicit hsc hsync Su J kη S hβ0 hgap he hB hL hP hJ hJB hn hS
  have heR : (Su.e : ℝ) ≤ η * N := he.trans (mul_le_mul_of_nonneg_right (inv_pow_le (by unfold keExp; omega)) hNpos.le)
  let adj : Q → Q → Prop := fun y z => z ≠ y ∧ ¬ Mergeable δ (⌊β * N ^ 2⌋₊ + Su.P) y z
  have hadj_symm : ∀ x y, adj x y ↔ adj y x := fun x y => by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun hm => h2 hm.symm⟩
  obtain ⟨cls_raw, hcls_raw⟩ := spectral_classes_dyadic (kξExp kη) (kKExp kη) le_rfl adj hadj_symm
  set t := ⌊β * N ^ 2⌋₊
  set t' := ⌊β' * N ^ 2⌋₊
  have hσ_eq : (S.card : ℝ) = s * N := by simp only [s]; field_simp
  have hββ'0 : 0 < β' - β := lt_of_lt_of_le (by positivity) hgap
  have ht_lo : β * N ^ 2 - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have ht_le : (t : ℝ) ≤ β * N ^ 2 := Nat.floor_le (by positivity)
  have ht'_lo : β' * N ^ 2 - 1 < (t' : ℝ) := Nat.sub_one_lt_floor _
  have htL : t + Su.L ≤ t' := by
    have h1 : (Su.L : ℝ) ≤ (β' - β) / 2 * N ^ 2 := by
      have hk : kεExp kη + 3 ≤ kMExp kη := kεExp_add3_le_kMExp kη
      exact hL.trans (mul_le_mul_of_nonneg_right (by
        calc (1 : ℝ) / 2 ^ kMExp kη ≤ 1 / 2 ^ (kεExp kη + 3) := inv_pow_le hk
          _ = (1 / 2 ^ (kεExp kη + 2)) / 2 := by rw [pow_succ']; ring
          _ ≤ (β' - β) / 2 := by linarith) (sq_nonneg _))
    have h2 : 4 ≤ (β' - β) * N := by
      have : (2 : ℝ) ^ (kεExp kη + 4) ≤ N := le_trans (pow_le_pow_right₀ (by norm_num) (by unfold kηAExp; omega)) hnR
      have e : (1 / (2 : ℝ) ^ (kεExp kη + 2)) * (2 : ℝ) ^ (kεExp kη + 4) = 4 :=
        calc (1 / (2 : ℝ) ^ (kεExp kη + 2)) * (2 : ℝ) ^ (kεExp kη + 4)
            = (1 / (2 : ℝ) ^ (kεExp kη + 2)) * ((2 : ℝ) ^ (kεExp kη + 2) * 4) := by
                rw [show kεExp kη + 4 = (kεExp kη + 2) + 2 by omega, pow_add]; norm_num; ring
          _ = 4 := by field_simp
      have hm1 := mul_le_mul_of_nonneg_right hgap (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (kεExp kη + 4))
      have hm2 := mul_le_mul_of_nonneg_left this hββ'0.le
      linarith
    have : ((t + Su.L : ℕ) : ℝ) ≤ t' := by push_cast; nlinarith
    exact_mod_cast this
  have hSm : S.card ≤ Su.m := by
    rw [← hS Su.v (Su.hv.trans (by omega))]; exact card_le_card (img_mono (subset_univ _) _)
  have hSmR : (S.card : ℝ) ≤ Su.m := by exact_mod_cast hSm
  set Dthr' := ⌊6 * η * N⌋₊ + 1
  have hDthr'R : (Dthr' : ℝ) ≤ 6 * η * N + 1 := by
    simp only [Dthr']; push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 6 * η * N by positivity)]
  have hmin_lo : (Su.m : ℝ) - 4 * η * N ≤ min (Su.m : ℝ) (2 * S.card) :=
    le_min (by linarith [mul_pos hη_pos hNpos]) (by linarith)
  have hint : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      degE δ (t + Su.P) (img δ Su.R u) y < Dthr' := by
    intro u hu y hy
    have h1 := hdk u hu y hy
    have hc := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
    have hc_eq : ((img δ Su.R u).filter (adj y)).card + degE δ (t + Su.P) (img δ Su.R u) y + 1 = (img δ Su.R u).card := by
      rw [filter_adj_card_eq (adj y) (img δ Su.R u) _ _]; exact hc
    have hcR : (((img δ Su.R u).filter (adj y)).card : ℝ) +
        degE δ (t + Su.P) (img δ Su.R u) y + 1 = (img δ Su.R u).card := by exact_mod_cast hc_eq
    have hYmR : ((img δ Su.R u).card : ℝ) ≤ Su.m := Nat.cast_le.mpr (card_img_le _ _)
    have h1' : min (Su.m : ℝ) (2 * S.card) ≤ (((img δ Su.R u).filter (adj y)).card : ℝ) + η * N := by
      simpa only [filter_adj_card_eq (adj y) (img δ Su.R u) _ _] using h1
    have hltR : (degE δ (t + Su.P) (img δ Su.R u) y : ℝ) < Dthr' := by
      simp only [Dthr']; push_cast; linarith [Nat.lt_floor_add_one (6 * η * N), mul_pos hη_pos hNpos]
    exact Nat.cast_lt (α := ℝ).mp hltR
  have hdegY : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      Su.m ≤ ((img δ Su.R u).filter (adj y)).card + (Su.e + Dthr') := by
    intro u hu y hy
    have hc := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
    have hlt := hint u hu y hy
    have hY := Su.Ru_loss u hu
    have hc_eq : ((img δ Su.R u).filter (adj y)).card + degE δ (t + Su.P) (img δ Su.R u) y + 1 = (img δ Su.R u).card := by
      rw [filter_adj_card_eq (adj y) (img δ Su.R u) _ _]; exact hc
    omega
  set B0 := ⌈ε0 * N⌉₊
  have hB0R : ε0 * N ≤ B0 := Nat.le_ceil _
  have hB0R' : (B0 : ℝ) < ε0 * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB0m : B0 ≤ Su.m := by
    have : (B0 : ℝ) ≤ Su.m := by linarith [mul_le_mul_of_nonneg_right hε0_s hNpos.le, hσ_eq]
    exact_mod_cast this
  set b := Su.m - B0
  have hbR : (b : ℝ) = Su.m - B0 := by simp only [b]; push_cast [Nat.cast_sub hB0m]; ring
  set ex := ⌊ε0 * N / 4⌋₊
  have hexR : ε0 * N / 4 - 1 < ex := Nat.sub_one_lt_floor _
  have hexR2 : (ex : ℝ) ≤ ε0 * N / 4 := Nat.floor_le (by positivity)
  have hθR : ((Su.e + Dthr' : ℕ) : ℝ) ≤ 7 * η * N + 1 := by push_cast; linarith
  have hgapB : 3 * ε0 * N / 4 ≤ (B0 : ℝ) - (Su.e + Dthr' : ℕ) := by linarith
  have hclsok : ∀ u u' : List α, u.length ≤ Su.P → u'.length ≤ Su.P →
      cls_raw (img δ Su.R u) = cls_raw (img δ Su.R u') →
      ((img δ Su.R u').filter (fun y => ((img δ Su.R u).filter (adj y)).card < b)).card ≤ ex := by
    intro u u' hu hu' hcl
    set X := img δ Su.R u; set Y := img δ Su.R u'
    set T := Y.filter (fun y => (X.filter (adj y)).card < b)
    have hsum := hcls_raw X Y hcl
    have hTsum : (T.card : ℝ) * ((B0 : ℝ) - (Su.e + Dthr' : ℕ)) ≤ ξ * N ^ 2 := by
      calc (T.card : ℝ) * ((B0 : ℝ) - (Su.e + Dthr' : ℕ))
          = ∑ _y ∈ T, ((B0 : ℝ) - (Su.e + Dthr' : ℕ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ T, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| :=
            sum_le_sum fun y hy => by
              rw [mem_filter] at hy
              have h1R : (Su.m : ℝ) ≤ ((Y.filter (adj y)).card : ℝ) + ((Su.e + Dthr' : ℕ) : ℝ) := by
                exact_mod_cast hdegY u' hu' y hy.1
              have h2R : ((X.filter (adj y)).card : ℝ) + 1 ≤ b := by exact_mod_cast hy.2
              rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith
        _ ≤ ∑ y : Q, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
        _ ≤ ξ * N ^ 2 := by
            refine le_trans (le_of_eq ?_) hsum
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1; congr 1
            · exact congrArg (Nat.cast (R := ℝ)) (filter_adj_card_eq (adj y) X _ _)
            · exact congrArg (Nat.cast (R := ℝ)) (filter_adj_card_eq (adj y) Y _ _)
    have h1 : (T.card : ℝ) * (3 * ε0 * N / 4) ≤ ξ * N ^ 2 :=
      (mul_le_mul_of_nonneg_left hgapB (Nat.cast_nonneg _)).trans hTsum
    have h2 : ξ * N ^ 2 = (ε0 * N / 12) * (3 * ε0 * N / 4) := by rw [hξ_eq]; ring
    rw [h2] at h1
    have h3 : (T.card : ℝ) ≤ ε0 * N / 12 := le_of_mul_le_mul_right h1 (by positivity)
    exact_mod_cast (show (T.card : ℝ) ≤ ex by linarith)
  have hnum : b + ex + (Su.e + Dthr') ≤ Su.m := by
    have h0 : 0 ≤ ε0 * N := by positivity
    have hcast : ((ex + (Su.e + Dthr') : ℕ) : ℝ) ≤ (B0 : ℝ) := by
      rw [Nat.cast_add]; linarith only [hgapB, hexR2, h0]
    have : ex + (Su.e + Dthr') ≤ B0 := Nat.cast_le (α := ℝ).mp hcast
    omega
  have hPK : 2 ^ kKExp kη * n < Su.P := Nat.cast_lt (α := ℝ).mp (by push_cast; exact hPbig)
  have hD0 : 1 ≤ b - Su.e := by
    have h1 : (1 : ℝ) + Su.e ≤ b := by linarith [mul_le_mul_of_nonneg_right hε0_s hNpos.le, hσ_eq]
    have h2 : 1 + Su.e ≤ b := Nat.cast_le (α := ℝ).mp (by push_cast; exact h1)
    omega
  have hS2 : 2 ≤ S.card := Nat.cast_le (α := ℝ).mp (by push_cast; rw [hσ_eq]; nlinarith)
  have hcount := Su.sec45_count hsc hsync S t t' b (2 ^ kKExp kη) Dthr' ex cls_raw hS hS2 htL
    hint hclsok hnum hPK hD0
  have hbe : b - Su.e ≤ n := le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) Su.m_le_card)
  set x := n - (b - Su.e)
  have hxR : (x : ℝ) = N - (Su.m - B0 - Su.e) := by
    have : Su.e ≤ b := by omega
    simp only [x]; push_cast [Nat.cast_sub hbe, Nat.cast_sub this]; rw [hbR]
  have hc_eq : ((n - Su.m : ℕ) : ℝ) = N - Su.m := Nat.cast_sub Su.m_le_card
  have hxle : (x : ℝ) ≤ (x0 + 2 * ε0) * N := by
    have hcx : c ≤ x0 := le_max_left _ _
    have : N - Su.m = c * N := by simp only [c]; rw [hc_eq]; field_simp
    linarith [mul_le_mul_of_nonneg_right hcx hNpos.le]
  have hch : 2 * Nat.choose x 2 ≤ x * x := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hcountR : 2 * (t : ℝ) ≤ (x : ℝ) * x + (2 ^ kKExp kη : ℝ) * (N * Dthr') := by
    have h1 : ((2 * t : ℕ) : ℝ) ≤ ((2 * Nat.choose x 2 + 2 ^ kKExp kη * (n * Dthr') : ℕ) : ℝ) := by exact_mod_cast hcount
    have h2 : ((2 * Nat.choose x 2 : ℕ) : ℝ) ≤ (x : ℝ) * x := by exact_mod_cast hch
    push_cast at h1 h2; linarith only [h1, h2]
  have hxx : (x : ℝ) * x ≤ (x0 + 2 * ε0) ^ 2 * N ^ 2 := by
    have := mul_le_mul hxle hxle (Nat.cast_nonneg _) (by positivity)
    linarith [show (x0 + 2 * ε0) * N * ((x0 + 2 * ε0) * N) = (x0 + 2 * ε0) ^ 2 * N ^ 2 by ring]
  have hK0 : (0 : ℝ) ≤ (2 : ℝ) ^ kKExp kη := by positivity
  have hKD : (2 : ℝ) ^ kKExp kη * (N * Dthr') ≤ 6 * (2 : ℝ) ^ kKExp kη * η * N ^ 2 + (2 : ℝ) ^ kKExp kη * N := by
    calc (2 : ℝ) ^ kKExp kη * (N * Dthr')
        ≤ (2 : ℝ) ^ kKExp kη * (N * (6 * η * N + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDthr'R hNpos.le) hK0
      _ = 6 * (2 : ℝ) ^ kKExp kη * η * N ^ 2 + (2 : ℝ) ^ kKExp kη * N := by ring
  have hcsq : (x0 + 2 * ε0) ^ 2 ≤ x0 ^ 2 + ε / 2 := by
    have h1 : (x0 + 2 * ε0) ^ 2 ≤ x0 ^ 2 + 4 * ε0 + 4 * ε0 ^ 2 := by nlinarith only [hx0_0, hx0_1, hε0_pos]
    have h2 : ε0 ^ 2 ≤ ε0 := by nlinarith only [hε0_pos, hε0_1]
    linarith only [h1, h2, hε0_eq]
  have hKη : 6 * (2 : ℝ) ^ kKExp kη * η ≤ ε / 8 := by
    simp only [η, ε, kηAExp]
    have : (2 : ℝ) ^ kKExp kη * (1 / 2 ^ (kKExp kη + kεExp kη + 11)) =
        1 / 2 ^ (kεExp kη + 11) := by
      rw [show (2 : ℝ) ^ (kKExp kη + kεExp kη + 11) = 2 ^ kKExp kη * 2 ^ (kεExp kη + 11) by
        rw [← pow_add, add_assoc]]
      field_simp
    have h8 : 6 * (2 : ℝ) ^ kKExp kη * (1 / 2 ^ (kKExp kη + kεExp kη + 11)) ≤
        8 / 2 ^ (kεExp kη + 11) := by
      rw [mul_assoc, this]
      linarith only [show (0 : ℝ) ≤ 1 / 2 ^ (kεExp kη + 11) by positivity, show 6 * (1 / (2 : ℝ) ^ (kεExp kη + 11)) = 6 / (2 : ℝ) ^ (kεExp kη + 11) by ring, show (8 : ℝ) / 2 ^ (kεExp kη + 11) = 6 / 2 ^ (kεExp kη + 11) + 2 * (1 / 2 ^ (kεExp kη + 11)) by ring]
    have hpow : (8 : ℝ) / 2 ^ (kεExp kη + 11) = 1 / 2 ^ (kεExp kη + 8) := by
      rw [show kεExp kη + 11 = (kεExp kη + 8) + 3 by omega, pow_add]; norm_num; ring
    have hε8 : (1 : ℝ) / 2 ^ (kεExp kη + 1) / 8 = 1 / 2 ^ (kεExp kη + 4) := by
      rw [show kεExp kη + 4 = (kεExp kη + 1) + 3 by omega, pow_add]; norm_num; ring
    linarith [inv_pow_le (a := kεExp kη + 4) (b := kεExp kη + 8) (by omega)]
  have hbig : 24 * ((2 : ℝ) ^ kKExp kη + 1) * N ≤ 3 * ε / 8 * N ^ 2 := by
    have : (2 : ℝ) ^ (kηAExp kη + 10) ≤ N := hnR
    have e : ε * (2 : ℝ) ^ (kηAExp kη + 10) = 2 ^ (kKExp kη + 20) := by
      simp only [ε, kηAExp]
      rw [show kKExp kη + kεExp kη + 11 + 10 = (kεExp kη + 1) + (kKExp kη + 20) by omega, pow_add]
      field_simp; ring
    have hK1 : 64 * ((2 : ℝ) ^ kKExp kη + 1) ≤ (2 : ℝ) ^ (kKExp kη + 20) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ kKExp kη := one_le_pow₀ (by norm_num)
      rw [pow_add]; norm_num; linarith
    have hεN : 64 * ((2 : ℝ) ^ kKExp kη + 1) ≤ ε * N := by
      have hm := mul_le_mul_of_nonneg_left hnR hε_pos.le
      linarith only [e, hK1, hm]
    have hm := mul_le_mul_of_nonneg_right hεN hNpos.le
    linarith only [hm]
  have hxx' : (x : ℝ) * x ≤ (x0 ^ 2 + ε / 2) * N ^ 2 :=
    hxx.trans (mul_le_mul_of_nonneg_right hcsq (sq_nonneg N))
  have hKη' : 6 * (2 : ℝ) ^ kKExp kη * η * N ^ 2 ≤ ε / 8 * N ^ 2 :=
    mul_le_mul_of_nonneg_right hKη (sq_nonneg N)
  have ht_lo' : 2 * β * N ^ 2 - 2 < 2 * (t : ℝ) := by
    calc 2 * β * N ^ 2 - 2 = 2 * (β * N ^ 2 - 1) := by ring
      _ < 2 * (t : ℝ) := mul_lt_mul_of_pos_left ht_lo (by norm_num)
  have hsum_hi : (x : ℝ) * x + (2 : ℝ) ^ kKExp kη * (N * Dthr') ≤
      (x0 ^ 2 + 5 * ε / 8) * N ^ 2 + (2 : ℝ) ^ kKExp kη * N := by
    calc (x : ℝ) * x + (2 : ℝ) ^ kKExp kη * (N * Dthr')
        ≤ (x0 ^ 2 + ε / 2) * N ^ 2 + (6 * (2 : ℝ) ^ kKExp kη * η * N ^ 2 + (2 : ℝ) ^ kKExp kη * N) :=
          add_le_add hxx' hKD
      _ ≤ (x0 ^ 2 + ε / 2) * N ^ 2 + (ε / 8 * N ^ 2 + (2 : ℝ) ^ kKExp kη * N) :=
          add_le_add_right (add_le_add_left hKη' _) _
      _ = (x0 ^ 2 + 5 * ε / 8) * N ^ 2 + (2 : ℝ) ^ kKExp kη * N := by ring
  have hbig' : (2 : ℝ) ^ kKExp kη * N + 2 < 3 * ε / 8 * N ^ 2 := by
    have h2 : (2 : ℝ) ≤ 2 * N := by linarith only [hN1]
    have hKpos : (0 : ℝ) < (2 : ℝ) ^ kKExp kη := by positivity
    have h3 : (2 : ℝ) ^ kKExp kη * N + 2 ≤ 2 * ((2 : ℝ) ^ kKExp kη + 1) * N := by
      have : (2 : ℝ) ^ kKExp kη * N ≤ 2 * (2 : ℝ) ^ kKExp kη * N := by
        linarith only [mul_pos hKpos hNpos]
      have : 2 * ((2 : ℝ) ^ kKExp kη + 1) * N = 2 * (2 : ℝ) ^ kKExp kη * N + 2 * N := by ring
      linarith only [h2, this, mul_pos hKpos hNpos]
    have h4 : 2 * ((2 : ℝ) ^ kKExp kη + 1) * N < 24 * ((2 : ℝ) ^ kKExp kη + 1) * N := by
      have : (0 : ℝ) < ((2 : ℝ) ^ kKExp kη + 1) * N := by positivity
      calc 2 * ((2 : ℝ) ^ kKExp kη + 1) * N
          = 2 * (((2 : ℝ) ^ kKExp kη + 1) * N) := by ring
        _ < 24 * (((2 : ℝ) ^ kKExp kη + 1) * N) := mul_lt_mul_of_pos_right (by norm_num) this
        _ = 24 * ((2 : ℝ) ^ kKExp kη + 1) * N := by ring
    exact (h3.trans_lt h4).trans_le hbig
  have hβ_n : (x0 ^ 2 + ε) * N ^ 2 ≤ 2 * β * N ^ 2 :=
    mul_le_mul_of_nonneg_right hβ (sq_nonneg N)
  have htot : 2 * (t : ℝ) < 2 * β * N ^ 2 - 2 := by
    calc 2 * (t : ℝ)
        ≤ (x0 ^ 2 + 5 * ε / 8) * N ^ 2 + (2 : ℝ) ^ kKExp kη * N := hcountR.trans hsum_hi
      _ = (x0 ^ 2 + ε) * N ^ 2 - 3 * ε / 8 * N ^ 2 + (2 : ℝ) ^ kKExp kη * N := by ring
      _ < (x0 ^ 2 + ε) * N ^ 2 - 2 := by
          have : (2 : ℝ) ^ kKExp kη * N - 3 * ε / 8 * N ^ 2 < -2 := by linarith only [hbig']
          linarith only [this]
      _ ≤ 2 * β * N ^ 2 - 2 := sub_le_sub_right hβ_n 2
  exact (not_lt_of_ge htot.le) ht_lo'

open Classical in
/-- Clean exact Case A for `1 - c ≤ 2 * s` (so `mm = Su.m`). -/
theorem caseA_strict (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ) (S : Finset Q) {β β' : ℝ}
    (hβ0 : 0 < β) (hgap : (1 / (2 : ℝ) ^ (kεExp kη + 2)) ≤ β' - β)
    (hs : (1 / (2 : ℝ) ^ kεExp kη) ≤ (S.card : ℝ) / Fintype.card Q)
    (h2s : 1 - (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q) ≤ 2 * ((S.card : ℝ) / Fintype.card Q))
    (hβ : (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q) ^ 2 + (1 / (2 : ℝ) ^ (kεExp kη + 1)) ≤ 2 * β)
    (hPbig : (2 : ℝ) ^ kKExp kη * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q)
    (hS : ∀ w : List α, w.length ≤ ⌊β' * (Fintype.card Q : ℝ) ^ 2⌋₊ → (img δ S w).card = S.card) :
    False := by
  have hNpos : (0 : ℝ) < Fintype.card Q := by
    exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hm_eq : (Su.m : ℝ) = Fintype.card Q - ((Fintype.card Q - Su.m : ℕ) : ℝ) := by
    rw [Nat.cast_sub Su.m_le_card]; ring
  have hstrip : (Su.m : ℝ) - 2 * (S.card : ℝ) ≤ 4 * (1 / (2 : ℝ) ^ kηAExp kη) * Fintype.card Q := by
    have hle : (Su.m : ℝ) - 2 * (S.card : ℝ) ≤ 0 := by
      have : (1 - ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q) * Fintype.card Q ≤
          (2 * ((S.card : ℝ) / Fintype.card Q)) * Fintype.card Q :=
        mul_le_mul_of_nonneg_right h2s hNpos.le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hNpos.ne', mul_assoc, div_mul_cancel₀ _ hNpos.ne'] at this
      linarith
    linarith [show (0 : ℝ) ≤ 4 * (1 / (2 : ℝ) ^ kηAExp kη) * Fintype.card Q by positivity]
  have hmax : max (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q)
      (1 - 2 * ((S.card : ℝ) / Fintype.card Q)) = ((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q :=
    max_eq_left (by linarith)
  rw [← hmax] at hβ
  exact caseA_explicit hsc hsync Su J kη S hβ0 hgap hs hstrip hβ hPbig he hB hL hP hJ hJB hn hS

/-- Explicit Case B (`2s < 1 - c`): uses only `deg2_explicit` and `sec6_edges` (no spectral classes). -/
theorem caseB_explicit (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ) (S : Finset Q) {β β' : ℝ}
    (hβ0 : 0 < β) (hgap : (1 / (2 : ℝ) ^ (kεExp kη + 2)) ≤ β' - β)
    (hs : (1 / (2 : ℝ) ^ kεExp kη) ≤ (S.card : ℝ) / Fintype.card Q)
    (h2s : 2 * ((S.card : ℝ) / Fintype.card Q) < 1 - (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q))
    (hβ : 2 * gc (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q) ((S.card : ℝ) / Fintype.card Q) +
      (1 / (2 : ℝ) ^ (kεExp kη + 1)) ≤ 2 * β)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q)
    (hS : ∀ w : List α, w.length ≤ ⌊β' * (Fintype.card Q : ℝ) ^ 2⌋₊ → (img δ S w).card = S.card) :
    False := by
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  set c : ℝ := ((n - Su.m : ℕ) : ℝ) / N
  set s : ℝ := (S.card : ℝ) / N
  set η : ℝ := 1 / (2 : ℝ) ^ kηAExp kη
  set ε : ℝ := 1 / (2 : ℝ) ^ (kεExp kη + 1)
  have hnR : (2 : ℝ) ^ (kηAExp kη + 10) ≤ N := pow_two_cast_le hn
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hnR
  have hηN : 1024 ≤ η * N := by
    have : η * N = N / (2 : ℝ) ^ kηAExp kη := by simp only [η]; ring
    rw [this, le_div_iff₀ (by positivity)]
    have : (1024 : ℝ) * 2 ^ kηAExp kη ≤ 2 ^ (kηAExp kη + 10) := by rw [pow_add]; nlinarith [show (0 : ℝ) ≤ 2 ^ kηAExp kη by positivity]
    linarith
  have hηε : 4 * η < ε := by
    have h1 : 4 * η ≤ 1 / (2 : ℝ) ^ (kεExp kη + 9) := by
      simp only [η]
      calc 4 * (1 / (2 : ℝ) ^ kηAExp kη) ≤ 4 * (1 / (2 : ℝ) ^ (kεExp kη + 11)) :=
            mul_le_mul_of_nonneg_left (inv_pow_le (by unfold kηAExp; omega)) (by norm_num)
        _ = 1 / (2 : ℝ) ^ (kεExp kη + 9) := by
            rw [show kεExp kη + 11 = (kεExp kη + 9) + 2 by omega, pow_add]; norm_num; ring
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (kεExp kη + 9) < ε := by
      simp only [ε]; exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    linarith
  have hdk := deg2_explicit hsc hsync Su J kη S hβ0 hgap he hB hL hP hJ hJB hn hS
  have h2Sm : 2 * S.card ≤ Su.m := by
    have h1 : (2 * s) * N < (1 - c) * N := mul_lt_mul_of_pos_right h2s hNpos
    have hc_eq : c * N = N - Su.m := by
      simp only [c]; rw [div_mul_cancel₀ _ hNpos.ne', Nat.cast_sub Su.m_le_card]
    have hs_eq : s * N = S.card := by simp only [s]; exact div_mul_cancel₀ _ hNpos.ne'
    have : ((2 * S.card : ℕ) : ℝ) < Su.m := by push_cast; linarith
    exact_mod_cast this.le
  have hS2 : 2 ≤ S.card := by
    have hs_eq : (S.card : ℝ) = s * N := by simp only [s]; field_simp
    have h1 : (1 / (2 : ℝ) ^ kεExp kη) * (2 : ℝ) ^ (kηAExp kη + 10) ≤ s * N := by
      have h2 : (1 / (2 : ℝ) ^ kεExp kη) * (2 : ℝ) ^ (kηAExp kη + 10) ≤ (1 / (2 : ℝ) ^ kεExp kη) * N :=
        mul_le_mul_of_nonneg_left hnR (by positivity)
      nlinarith
    have h3 : (2 : ℝ) ≤ (1 / (2 : ℝ) ^ kεExp kη) * (2 : ℝ) ^ (kηAExp kη + 10) := by
      rw [show kηAExp kη + 10 = kεExp kη + (kKExp kη + 21) by unfold kηAExp; omega, pow_add]
      field_simp; have : (1 : ℝ) ≤ 2 ^ kKExp kη := one_le_pow₀ (by norm_num); rw [pow_add]; norm_num; linarith
    exact_mod_cast (show (2 : ℝ) ≤ S.card by linarith)
  set E := ⌈η * N⌉₊
  have hE1 : (E : ℝ) < η * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hslow : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      2 * S.card - E ≤ ((img δ Su.R u).filter (fun z => z ≠ y ∧ ¬ Mergeable δ (⌊β * N ^ 2⌋₊ + Su.P) y z)).card := by
    intro u hu y hy
    have h1 := hdk u hu y hy
    have hmin : min (Su.m : ℝ) (2 * (S.card : ℝ)) = 2 * (S.card : ℝ) :=
      min_eq_right (by exact_mod_cast h2Sm)
    rw [hmin] at h1
    have hE2 : η * N ≤ E := Nat.le_ceil _
    have h2 : ((2 * S.card : ℕ) : ℝ) ≤ ((((img δ Su.R u).filter
        (fun z => z ≠ y ∧ ¬ Mergeable δ (⌊β * N ^ 2⌋₊ + Su.P) y z)).card + E : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := (Nat.cast_le (α := ℝ)).1 h2
    omega
  set t := ⌊β * N ^ 2⌋₊
  set t' := ⌊β' * N ^ 2⌋₊
  have hE' := two_mul_le_pairsE_of_incomp' hsync hS2 (Nat.floor_le_floor (by
    have hββ' : β ≤ β' := by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (kεExp kη + 2) by positivity]
    nlinarith [sq_nonneg N]) : t ≤ t') hS
  have h6 := Su.sec6_edges hsc t (2 * S.card - E) hslow hE'
  set C := n - Su.m
  set Dl := 2 * S.card - E
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have h6R : 2 * (t : ℝ) + (N * Dl + C * ((Dl + 1 - C : ℕ) : ℝ)) ≤ N * (N - 1) := by
    have h' : ((2 * t + (n * Dl + C * (Dl + 1 - C)) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h6
    push_cast [Nat.cast_sub hn1] at h'
    exact h'
  have ht_lo : β * N ^ 2 - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have hDlR : 2 * (S.card : ℝ) - E ≤ (Dl : ℝ) := by
    have : ((2 * S.card : ℕ) : ℤ) - E ≤ ((2 * S.card - E : ℕ) : ℤ) := by omega
    have h' : ((2 * S.card : ℕ) : ℝ) - E ≤ (Dl : ℝ) := by exact_mod_cast this
    push_cast at h'; exact h'
  have hCR : (C : ℝ) = c * N := by simp only [c]; exact (div_mul_cancel₀ _ hNpos.ne').symm
  have hσR : (S.card : ℝ) = s * N := by simp only [s]; exact (div_mul_cancel₀ _ hNpos.ne').symm
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [div_le_one hNpos]; exact Nat.cast_le.mpr (Nat.sub_le n Su.m)
  have hlast : c * max (2 * s - c) 0 * N ^ 2 - (E : ℝ) * N ≤ (C : ℝ) * ((Dl + 1 - C : ℕ) : ℝ) := by
    have hmax1 : max (2 * s - c) 0 * N - E ≤ ((Dl + 1 - C : ℕ) : ℝ) := by
      have h1 : (Dl : ℝ) + 1 - C ≤ ((Dl + 1 - C : ℕ) : ℝ) := by
        have : ((Dl + 1 : ℕ) : ℤ) - C ≤ ((Dl + 1 - C : ℕ) : ℤ) := by omega
        exact_mod_cast this
      rcases le_total (2 * s - c) 0 with h | h
      · rw [max_eq_right h]; simp only [zero_mul, zero_sub]
        linarith [Nat.cast_nonneg (α := ℝ) (Dl + 1 - C), Nat.cast_nonneg (α := ℝ) E]
      · rw [max_eq_left h]; linarith
    have hmul := mul_le_mul_of_nonneg_left hmax1 (Nat.cast_nonneg (α := ℝ) C)
    rw [hCR] at hmul ⊢
    nlinarith [mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α := ℝ) E), hNpos]
  have hgc_eq : 2 * gc c s = 1 - 2 * s - c * max (2 * s - c) 0 := by
    rw [gc_of_lt (by linarith)]; unfold gl; ring
  rw [hgc_eq] at hβ
  have herr : 2 * (E : ℝ) * N + N + 2 < ε * N ^ 2 := by
    have h1 : 2 * (E : ℝ) * N + N + 2 ≤ 2 * (η * N + 1) * N + N + 2 := by nlinarith
    have h2 : 3 * N + 2 ≤ 2 * η * N ^ 2 := by nlinarith
    have h3 : 4 * η * N ^ 2 < ε * N ^ 2 := mul_lt_mul_of_pos_right hηε (sq_pos_of_pos hNpos)
    linarith
  nlinarith

open Classical in
/-- Uniform step bound (10) at the automaton's actual parameter `c = (n - Su.m) / n`. -/
theorem step_unif_explicit (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J kη : ℕ)
    (hPbig : (2 : ℝ) ^ kKExp kη * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kη) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kη + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kη) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kη + 10) ≤ Fintype.card Q) :
    ∀ r : ℕ, Fintype.card Q - Su.m ≤ r → r + 2 ≤ Fintype.card Q →
      (1 / (2 : ℝ) ^ kεExp kη) * Fintype.card Q ≤ ((Fintype.card Q - r : ℕ) : ℝ) →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤
        (gc (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q)
          (((Fintype.card Q - r : ℕ) : ℝ) / Fintype.card Q) + (1 / (2 : ℝ) ^ kεExp kη)) *
          (Fintype.card Q : ℝ) ^ 2 := by
  intro r _ hr2 hrs
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  set c : ℝ := ((n - Su.m : ℕ) : ℝ) / N
  set s : ℝ := ((n - r : ℕ) : ℝ) / N
  set ε : ℝ := 1 / (2 : ℝ) ^ kεExp kη
  set η : ℝ := 1 / (2 : ℝ) ^ kηAExp kη
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos _) hn)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [div_le_one hNpos]; exact Nat.cast_le.mpr (Nat.sub_le n Su.m)
  have hs0 : ε ≤ s := by rw [le_div_iff₀ hNpos]; exact hrs
  by_contra hgt; push Not at hgt
  obtain ⟨w, hwl, hwd⟩ := lam_spec hsync (show r ≤ n - 1 by omega)
  have hΔpos : lam δ r < lam δ (r + 1) := by
    have : (0 : ℝ) < ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) :=
      lt_of_le_of_lt (mul_nonneg (add_nonneg (gc_nonneg hc0 hc1) (by positivity)) (sq_nonneg _)) hgt
    have : 0 < lam δ (r + 1) - lam δ r := by exact_mod_cast this
    omega
  have hd_eq := defi_eq_of_lt hsync (by omega) hΔpos hwl hwd
  set S : Finset Q := img δ univ w
  have hScard : S.card = n - r := by
    have := card_img_add_defi (δ := δ) w; simp only [S]; omega
  have hS_s : (S.card : ℝ) / N = s := by simp only [s, hScard]
  set β' : ℝ := gc c s + ε
  set β : ℝ := gc c s + ε / 2
  have hβ0 : 0 < β := add_pos_of_nonneg_of_pos (gc_nonneg hc0 hc1) (by positivity)
  have hgap : (1 / (2 : ℝ) ^ (kεExp kη + 2)) ≤ β' - β := by
    simp only [β', β, ε]
    have e : (1 : ℝ) / 2 ^ kεExp kη - 1 / 2 ^ kεExp kη / 2 = 1 / 2 ^ (kεExp kη + 1) := by
      rw [pow_succ]; ring
    linarith [inv_pow_le (a := kεExp kη + 1) (b := kεExp kη + 2) (by omega)]
  have hβ_eps : 2 * gc c s + (1 / (2 : ℝ) ^ (kεExp kη + 1)) ≤ 2 * β := by
    have h2β : 2 * β = 2 * gc c s + (1 / (2 : ℝ) ^ kεExp kη) := by simp only [β, ε]; ring
    have hle : (1 : ℝ) / 2 ^ (kεExp kη + 1) ≤ 1 / 2 ^ kεExp kη := inv_pow_le (by omega)
    rw [h2β]; exact add_le_add_right hle _
  have hS_incomp : ∀ u : List α, u.length ≤ ⌊β' * N ^ 2⌋₊ → (img δ S u).card = S.card := by
    intro u hu
    apply le_antisymm (card_img_le _ _)
    by_contra hlt; push Not at hlt
    have hdu : r + 1 ≤ defi δ (w ++ u) := by
      have hi : img δ univ (w ++ u) = img δ S u := by simp [S, img_append]
      have h1 := card_img_add_defi (δ := δ) (w ++ u)
      rw [hi] at h1; omega
    have hle := lam_succ_le hwd (by simpa [S] using hlt)
    have hβ'0 : 0 ≤ β' := by linarith [hβ0, hgap, show (0 : ℝ) < 1 / (2 : ℝ) ^ (kεExp kη + 2) by positivity]
    have huR : (u.length : ℝ) ≤ β' * N ^ 2 :=
      (Nat.cast_le.mpr hu).trans (Nat.floor_le (mul_nonneg hβ'0 (sq_nonneg N)))
    have : ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤ (u.length : ℝ) := by
      exact_mod_cast (show lam δ (r + 1) - lam δ r ≤ u.length by omega)
    linarith
  by_cases hcut : 1 - c - 2 * s < 4 * η
  · have hstrip : (Su.m : ℝ) - 2 * (S.card : ℝ) ≤ 4 * η * N := by
      have hc_eq : c * N = N - Su.m := by
        simp only [c]; rw [div_mul_cancel₀ _ hNpos.ne', Nat.cast_sub Su.m_le_card]
      have hs_eq : s * N = S.card := by rw [← hS_s]; exact div_mul_cancel₀ _ hNpos.ne'
      nlinarith [mul_lt_mul_of_pos_right hcut hNpos]
    exact caseA_explicit hsc hsync Su J kη S hβ0 hgap (by rwa [hS_s]) hstrip
      (by
        rw [hS_s]
        have hsq : (max c (1 - 2 * s)) ^ 2 ≤ 2 * gc c s + (1 / (2 : ℝ) ^ (kεExp kη + 1)) := by
          by_cases hsge : (1 - c) / 2 ≤ s
          · rw [gc_of_ge hsge, max_eq_left (by linarith)]
            linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (kεExp kη + 1) by positivity]
          · push Not at hsge
            rw [gc_of_lt hsge, max_eq_right (by linarith)]
            unfold gl
            have h12 : 1 - 2 * s ≤ c + 4 * η := by linarith
            have hη4 : 12 * η ≤ 1 / (2 : ℝ) ^ (kεExp kη + 1) := by
              simp only [η]
              calc 12 * (1 / (2 : ℝ) ^ kηAExp kη) ≤ 16 * (1 / (2 : ℝ) ^ (kεExp kη + 11)) := by
                    have := inv_pow_le (a := kεExp kη + 11) (b := kηAExp kη) (by unfold kηAExp; omega)
                    nlinarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (kεExp kη + 11) by positivity]
                _ = 1 / (2 : ℝ) ^ (kεExp kη + 7) := by
                    rw [show kεExp kη + 11 = (kεExp kη + 7) + 4 by omega, pow_add]; norm_num; ring
                _ ≤ 1 / (2 : ℝ) ^ (kεExp kη + 1) := inv_pow_le (by omega)
            have hgl_c : c ^ 2 ≤ 2 * (1/2 - s - c * max (2 * s - c) 0 / 2) := by
              rcases le_total (2 * s - c) 0 with hm | hm
              · rw [max_eq_right hm]; nlinarith [mul_nonneg hc0 (sub_nonneg.2 hc1)]
              · rw [max_eq_left hm]; nlinarith [mul_lt_mul_of_pos_right hsge (show 0 < 1 + c by linarith)]
            have hη1 : 4 * η ≤ 1 := by
              have : (1 : ℝ) / 2 ^ (kεExp kη + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
              linarith
            have hcsq : (1 - 2 * s) ^ 2 ≤ c ^ 2 + 12 * η := by nlinarith
            linarith
        simp only [β, ε] at hβ_eps ⊢
        rw [show (1 : ℝ) / 2 ^ kεExp kη = 2 * (1 / 2 ^ (kεExp kη + 1)) by rw [pow_succ]; ring]
        linarith)
      hPbig he hB hL hP hJ hJB hn hS_incomp
  · push Not at hcut
    have h2s : 2 * ((S.card : ℝ) / N) < 1 - c := by
      rw [hS_s]; linarith [show (0 : ℝ) < 4 * η from mul_pos (by norm_num) (by positivity)]
    exact caseB_explicit hsc hsync Su J kη S hβ0 hgap (by rwa [hS_s]) h2s (by rwa [hS_s])
      he hB hL hP hJ hJB hn hS_incomp

open Classical in
/-- Parameterized near-`1/2` Case A check (uses `kK0`, `kη_h = kK0 + 10`, `ε = 1/32`).
Proves any set `S` with `|S|/n ≥ 1/8`, `c ≤ 1/2 + η_h`, `1 - 2s ≤ 1/2 + 2η_h`, `m - 2|S| ≤ η_h * n`
cannot stay incompressible for `⌊3/16 * n²⌋₊` steps. -/
theorem caseA_half_from (kK0 : ℕ) (hkK0 : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kK0)
    (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J : ℕ) (S : Finset Q)
    (hs : (1 : ℝ) / 8 ≤ (S.card : ℝ) / Fintype.card Q)
    (hc_hi : (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q) ≤ 1/2 + 1 / (2 : ℝ) ^ (kK0 + 10))
    (hs_lo : 1 - 2 * ((S.card : ℝ) / Fintype.card Q) ≤ 1/2 + 2 * (1 / (2 : ℝ) ^ (kK0 + 10)))
    (hstrip : (Su.m : ℝ) - 2 * (S.card : ℝ) ≤ (1 / (2 : ℝ) ^ (kK0 + 10)) * Fintype.card Q)
    (hPbig : (2 : ℝ) ^ kK0 * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp (kK0 + 10)) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp (kK0 + 10)) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp (kK0 + 10)) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp (kK0 + 10)) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp (kK0 + 10) + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp (kK0 + 10)) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp (kK0 + 10) + 10) ≤ Fintype.card Q)
    (hS : ∀ w : List α, w.length ≤ ⌊(3 / 16 : ℝ) * (Fintype.card Q : ℝ) ^ 2⌋₊ → (img δ S w).card = S.card) :
    False := by
  set n := Fintype.card Q
  set N : ℝ := (n : ℝ)
  set c : ℝ := ((n - Su.m : ℕ) : ℝ) / N
  set s : ℝ := (S.card : ℝ) / N
  set ηh : ℝ := 1 / (2 : ℝ) ^ (kK0 + 10)
  set ε0 : ℝ := 1 / 512
  set ξ : ℝ := 1 / (2 : ℝ) ^ 22
  set β : ℝ := 5 / 32
  set β' : ℝ := 3 / 16
  have hnR : (2 : ℝ) ^ (kηAExp (kK0 + 10) + 10) ≤ N := pow_two_cast_le hn
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hnR
  have hηh_pos : 0 < ηh := by positivity
  have hKηh : (2 : ℝ) ^ kK0 * ηh = 1 / 1024 := by
    simp only [ηh]; rw [pow_add]; field_simp; norm_num
  have hηh_le : ηh ≤ 1 / (2 : ℝ) ^ 30 := inv_pow_le (by
    have h1 : 20 ≤ kK0 := le_trans (by norm_num : 20 ≤ (22 + 3) * 1)
      (le_trans (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))) hkK0)
    omega)
  have hη_deg : (1 : ℝ) / (2 : ℝ) ^ kηAExp (kK0 + 10) ≤ ηh := inv_pow_le (kηAExp_ge (kK0 + 10))
  have hgap : (1 / (2 : ℝ) ^ (kεExp (kK0 + 10) + 2)) ≤ β' - β := by
    have : β' - β = 1 / 2 ^ 5 := by norm_num [β', β]
    rw [this]; exact inv_pow_le (by unfold kεExp kgExp; omega)
  have hdk := deg2_explicit hsc hsync Su J (kK0 + 10) S (by norm_num [β]) hgap he hB hL hP hJ hJB hn hS
  have heR : (Su.e : ℝ) ≤ ηh * N :=
    he.trans (mul_le_mul_of_nonneg_right (inv_pow_le ((kηAExp_ge (kK0 + 10)).trans (keExp_ge_kηA (kK0 + 10)))) hNpos.le)
  have hkK22 : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kK0 := hkK0
  let adj : Q → Q → Prop := fun y z => z ≠ y ∧ ¬ Mergeable δ (⌊β * N ^ 2⌋₊ + Su.P) y z
  have hadj_symm : ∀ x y, adj x y ↔ adj y x := fun x y => by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun hm => h2 hm.symm⟩
  obtain ⟨cls_raw, hcls_raw⟩ := spectral_classes_dyadic 22 kK0 hkK22 adj hadj_symm
  set t := ⌊β * N ^ 2⌋₊
  set t' := ⌊β' * N ^ 2⌋₊
  have hS2 : 2 ≤ S.card := by
    have hσ : (S.card : ℝ) = s * N := by simp only [s]; field_simp
    have hN16 : (16 : ℝ) ≤ N := le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 4)
      (le_trans (pow_le_pow_right₀ (by norm_num) (by unfold kηAExp; omega)) hnR)
    exact_mod_cast (show (2 : ℝ) ≤ S.card by nlinarith)
  have htL : t + Su.L ≤ t' := by
    have hL1 : (Su.L : ℝ) ≤ (1 / 64) * N ^ 2 :=
      hL.trans (mul_le_mul_of_nonneg_right (by
        have h6 : 6 ≤ kMExp (kK0 + 10) := six_le_kMExp (kK0 + 10)
        simpa [show (2 : ℝ) ^ 6 = 64 by norm_num] using inv_pow_le h6) (sq_nonneg _))
    have hN256 : (256 : ℝ) ≤ N := le_trans (by norm_num : (256 : ℝ) ≤ 2 ^ 8)
      (le_trans (pow_le_pow_right₀ (by norm_num) (by unfold kηAExp; omega)) hnR)
    have : ((t + Su.L : ℕ) : ℝ) ≤ t' := by
      push_cast
      have hf1 : (t : ℝ) ≤ β * N ^ 2 := Nat.floor_le (by positivity)
      have hf2 : β' * N ^ 2 - 1 < (t' : ℝ) := Nat.sub_one_lt_floor (β' * N ^ 2)
      have hgapN : 1 ≤ (1 / 64 : ℝ) * N ^ 2 := by nlinarith
      have hβdiff : β' * N ^ 2 - β * N ^ 2 = (1 / 32 : ℝ) * N ^ 2 := by simp only [β', β]; ring
      have hsum : (t : ℝ) + Su.L ≤ β * N ^ 2 + (1 / 64) * N ^ 2 := add_le_add hf1 hL1
      have hmid : β * N ^ 2 + (1 / 64) * N ^ 2 = β' * N ^ 2 - (1 / 64) * N ^ 2 := by linarith only [hβdiff]
      exact (hsum.trans_eq hmid).trans ((by linarith only [hgapN] : β' * N ^ 2 - (1 / 64) * N ^ 2 ≤ β' * N ^ 2 - 1).trans hf2.le)
    exact_mod_cast this
  have hηhN : 1024 ≤ ηh * N := by
    have : ηh * N = N / (2 : ℝ) ^ (kK0 + 10) := by simp only [ηh]; ring
    rw [this, le_div_iff₀ (by positivity)]
    have : (1024 : ℝ) * 2 ^ (kK0 + 10) ≤ 2 ^ (kηAExp (kK0 + 10) + 10) := by
      calc (1024 : ℝ) * 2 ^ (kK0 + 10) = 2 ^ ((kK0 + 10) + 10) := by rw [pow_add]; norm_num; ring
        _ ≤ 2 ^ (kηAExp (kK0 + 10) + 10) := pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (kηAExp_ge (kK0 + 10)) 10)
    linarith
  set Dthr' := ⌊3 * ηh * N⌋₊ + 1
  have hDthr'R : (Dthr' : ℝ) ≤ 3 * ηh * N + 1 := by
    simp only [Dthr']; push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 3 * ηh * N by positivity)]
  have hmin_lo : (Su.m : ℝ) - ηh * N ≤ min (Su.m : ℝ) (2 * S.card) :=
    le_min (by linarith [mul_pos hηh_pos hNpos]) (by linarith)
  have hint : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      degE δ (t + Su.P) (img δ Su.R u) y < Dthr' := by
    intro u hu y hy
    have h1 := hdk u hu y hy
    have hdeg := mul_le_mul_of_nonneg_right hη_deg hNpos.le
    have hc := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
    have hc_eq : ((img δ Su.R u).filter (adj y)).card + degE δ (t + Su.P) (img δ Su.R u) y + 1 = (img δ Su.R u).card := by
      rw [filter_adj_card_eq (adj y) (img δ Su.R u) _ _]; exact hc
    have hcR : (((img δ Su.R u).filter (adj y)).card : ℝ) +
        degE δ (t + Su.P) (img δ Su.R u) y + 1 = (img δ Su.R u).card := by exact_mod_cast hc_eq
    have hYmR : ((img δ Su.R u).card : ℝ) ≤ Su.m := Nat.cast_le.mpr (card_img_le _ _)
    have h1' : min (Su.m : ℝ) (2 * S.card) ≤ (((img δ Su.R u).filter (adj y)).card : ℝ) + (1 / (2 : ℝ) ^ kηAExp (kK0 + 10)) * N := by
      simpa only [filter_adj_card_eq (adj y) (img δ Su.R u) _ _] using h1
    have hltR : (degE δ (t + Su.P) (img δ Su.R u) y : ℝ) < Dthr' := by
      simp only [Dthr']; push_cast; linarith [Nat.lt_floor_add_one (3 * ηh * N), mul_pos hηh_pos hNpos]
    exact Nat.cast_lt (α := ℝ).mp hltR
  have hdegY : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      Su.m ≤ ((img δ Su.R u).filter (adj y)).card + (Su.e + Dthr') := by
    intro u hu y hy
    have hc := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
    have hlt := hint u hu y hy
    have hY := Su.Ru_loss u hu
    have hc_eq : ((img δ Su.R u).filter (adj y)).card + degE δ (t + Su.P) (img δ Su.R u) y + 1 = (img δ Su.R u).card := by
      rw [filter_adj_card_eq (adj y) (img δ Su.R u) _ _]; exact hc
    omega
  set B0 := ⌈ε0 * N⌉₊
  have hB0R : ε0 * N ≤ B0 := Nat.le_ceil _
  have hB0R' : (B0 : ℝ) < ε0 * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hSm : S.card ≤ Su.m := by
    rw [← hS Su.v (Su.hv.trans (by omega))]; exact card_le_card (img_mono (subset_univ _) _)
  have hSmR : (S.card : ℝ) ≤ Su.m := by exact_mod_cast hSm
  have hσR : (S.card : ℝ) = s * N := by simp only [s]; exact (div_mul_cancel₀ _ hNpos.ne').symm
  have hB0m : B0 ≤ Su.m := by
    have h1 : (1 / 8 : ℝ) * N ≤ (S.card : ℝ) := by rw [hσR]; nlinarith
    have hN512 : (512 : ℝ) ≤ N := by
      have : ηh * N ≤ (1 / (2 : ℝ) ^ 30) * N := mul_le_mul_of_nonneg_right hηh_le hNpos.le
      nlinarith
    have h2 : (1 : ℝ) ≤ ε0 * N := by norm_num [ε0]; linarith
    have hB0_le : (B0 : ℝ) ≤ Su.m := by
      have hN8 : ε0 * N + 1 ≤ (1 / 8 : ℝ) * N := by norm_num [ε0]; linarith only [hN512]
      exact calc (B0 : ℝ) ≤ ε0 * N + 1 := hB0R'.le
        _ ≤ (1 / 8 : ℝ) * N := hN8
        _ ≤ (S.card : ℝ) := h1
        _ ≤ (Su.m : ℝ) := hSmR
    exact Nat.cast_le (α := ℝ).mp hB0_le
  set b := Su.m - B0
  have hbR : (b : ℝ) = Su.m - B0 := by simp only [b]; push_cast [Nat.cast_sub hB0m]; ring
  set ex := ⌊ε0 * N / 4⌋₊
  have hexR : ε0 * N / 4 - 1 < ex := Nat.sub_one_lt_floor _
  have hexR2 : (ex : ℝ) ≤ ε0 * N / 4 := Nat.floor_le (by positivity)
  have hθR : ((Su.e + Dthr' : ℕ) : ℝ) ≤ 4 * ηh * N + 1 := by push_cast; linarith
  have hηh_ε0 : 5 * ηh ≤ ε0 / 4 := by
    have : (1 : ℝ) / 2 ^ 30 ≤ 1 / 4096 := by norm_num
    nlinarith [show ε0 = 1 / 512 by rfl]
  have hgapB : 3 * ε0 * N / 4 ≤ (B0 : ℝ) - (Su.e + Dthr' : ℕ) := by
    have h1 : (1 : ℝ) ≤ ηh * N := by linarith [hηhN]
    have h2 : 5 * ηh * N ≤ ε0 * N / 4 := by nlinarith [hηh_ε0]
    calc 3 * ε0 * N / 4 = ε0 * N - ε0 * N / 4 := by ring
      _ ≤ (B0 : ℝ) - (4 * ηh * N + 1) := by
          have h41 : 4 * ηh * N + 1 ≤ 5 * ηh * N := by
            calc 4 * ηh * N + 1 ≤ 4 * ηh * N + ηh * N := add_le_add_right h1 _
              _ = 5 * ηh * N := by ring
          exact sub_le_sub hB0R (h41.trans h2)
      _ ≤ (B0 : ℝ) - ((Su.e + Dthr' : ℕ) : ℝ) := sub_le_sub_left hθR (B0 : ℝ)
  have hclsok : ∀ u u' : List α, u.length ≤ Su.P → u'.length ≤ Su.P →
      cls_raw (img δ Su.R u) = cls_raw (img δ Su.R u') →
      ((img δ Su.R u').filter (fun y => ((img δ Su.R u).filter (adj y)).card < b)).card ≤ ex := by
    intro u u' hu hu' hcl
    set X := img δ Su.R u; set Y := img δ Su.R u'
    set T := Y.filter (fun y => (X.filter (adj y)).card < b)
    have hsum := hcls_raw X Y hcl
    have hTsum : (T.card : ℝ) * ((B0 : ℝ) - (Su.e + Dthr' : ℕ)) ≤ ξ * N ^ 2 := by
      calc (T.card : ℝ) * ((B0 : ℝ) - (Su.e + Dthr' : ℕ))
          = ∑ _y ∈ T, ((B0 : ℝ) - (Su.e + Dthr' : ℕ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ T, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| :=
            sum_le_sum fun y hy => by
              rw [mem_filter] at hy
              have h1R : (Su.m : ℝ) ≤ ((Y.filter (adj y)).card : ℝ) + ((Su.e + Dthr' : ℕ) : ℝ) := by
                exact_mod_cast hdegY u' hu' y hy.1
              have h2R : ((X.filter (adj y)).card : ℝ) + 1 ≤ b := by exact_mod_cast hy.2
              rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith
        _ ≤ ∑ y : Q, |((X.filter (adj y)).card : ℝ) - ((Y.filter (adj y)).card : ℝ)| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
        _ ≤ ξ * N ^ 2 := by
            refine le_trans (le_of_eq ?_) hsum
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1; congr 1
            · exact congrArg (Nat.cast (R := ℝ)) (filter_adj_card_eq (adj y) X _ _)
            · exact congrArg (Nat.cast (R := ℝ)) (filter_adj_card_eq (adj y) Y _ _)
    have h1 : (T.card : ℝ) * (3 * ε0 * N / 4) ≤ ξ * N ^ 2 :=
      (mul_le_mul_of_nonneg_left hgapB (Nat.cast_nonneg _)).trans hTsum
    have h2 : ξ * N ^ 2 = (ε0 * N / 12) * (3 * ε0 * N / 4) := by norm_num [ξ, ε0]; ring
    rw [h2] at h1
    have h3 : (T.card : ℝ) ≤ ε0 * N / 12 := le_of_mul_le_mul_right h1 (by positivity)
    have hN3072 : (3072 : ℝ) ≤ N := by
      have hmul : ηh * N ≤ (1 / (2 : ℝ) ^ 30) * N := mul_le_mul_of_nonneg_right hηh_le hNpos.le
      have h2 : (1024 : ℝ) * (2 : ℝ) ^ 30 ≤ N := by linarith only [hηhN, hmul]
      linarith only [h2, show (3072 : ℝ) ≤ 1024 * (2 : ℝ) ^ 30 by norm_num]
    have hεN6 : 6 ≤ ε0 * N := by norm_num [ε0]; linarith only [hN3072]
    have hle_ex : (T.card : ℝ) ≤ (ex : ℝ) := by
      have hmid : ε0 * N / 12 ≤ ε0 * N / 4 - 1 := by
        have hdiff : (ε0 * N - 6) / 6 = (ε0 * N / 4 - 1) - ε0 * N / 12 := by ring
        exact sub_nonneg.mp (hdiff ▸ div_nonneg (sub_nonneg.mpr hεN6) (by norm_num))
      exact (h3.trans hmid).trans hexR.le
    exact Nat.cast_le (α := ℝ).mp hle_ex
  have hnum : b + ex + (Su.e + Dthr') ≤ Su.m := by
    have h0 : 0 ≤ ε0 * N := by positivity
    have : ex + (Su.e + Dthr') ≤ B0 := Nat.cast_le (α := ℝ).mp (by
      rw [Nat.cast_add]
      calc (ex : ℝ) + ((Su.e + Dthr' : ℕ) : ℝ) ≤ ε0 * N / 4 + ((B0 : ℝ) - 3 * ε0 * N / 4) :=
            add_le_add hexR2 (by
              have := sub_le_sub_left hgapB (B0 : ℝ)
              calc ((Su.e + Dthr' : ℕ) : ℝ) = (B0 : ℝ) - ((B0 : ℝ) - ((Su.e + Dthr' : ℕ) : ℝ)) := by ring
                _ ≤ (B0 : ℝ) - 3 * ε0 * N / 4 := this)
        _ = (B0 : ℝ) - ε0 * N / 2 := by ring
        _ ≤ (B0 : ℝ) := sub_le_self _ (div_nonneg h0 (by norm_num)))
    omega
  have hPK : 2 ^ kK0 * n < Su.P := Nat.cast_lt (α := ℝ).mp (by push_cast; exact hPbig)
  have hD0 : 1 ≤ b - Su.e := by
    have hN512 : (512 : ℝ) ≤ N := by
      have hmul : ηh * N ≤ (1 / (2 : ℝ) ^ 30) * N := mul_le_mul_of_nonneg_right hηh_le hNpos.le
      linarith only [hηhN, hmul, show (512 : ℝ) ≤ 1024 * (2 : ℝ) ^ 30 by norm_num]
    have hσ8 : (1 / 8 : ℝ) * N ≤ (S.card : ℝ) := by rw [hσR]; exact mul_le_mul_of_nonneg_right hs hNpos.le
    have h1 : (1 : ℝ) + Su.e ≤ b := by
      have hSuE : (Su.e : ℝ) ≤ ηh * N := heR
      have hε0_le : ε0 * N + 1 + ηh * N + 1 ≤ (1 / 8 : ℝ) * N := by
        have : ηh ≤ 1 / 4096 := le_trans hηh_le (by norm_num)
        have hηN' : ηh * N ≤ (1 / 4096 : ℝ) * N := mul_le_mul_of_nonneg_right this hNpos.le
        have h2N : (2 : ℝ) ≤ (1 / 16 : ℝ) * N := by linarith only [hN512]
        norm_num [ε0]; linarith only [hN512, hηN', h2N]
      rw [hbR]
      have hB0_le' : (B0 : ℝ) + (Su.e : ℝ) + 1 ≤ (1 / 8 : ℝ) * N :=
        (add_le_add_left (add_le_add hB0R'.le hSuE) 1).trans hε0_le
      calc (1 : ℝ) + (Su.e : ℝ) = (B0 : ℝ) + (Su.e : ℝ) + 1 - (B0 : ℝ) := by ring
        _ ≤ (1 / 8 : ℝ) * N - (B0 : ℝ) := sub_le_sub_right hB0_le' _
        _ ≤ (S.card : ℝ) - (B0 : ℝ) := sub_le_sub_right hσ8 _
        _ ≤ (Su.m : ℝ) - (B0 : ℝ) := sub_le_sub_right hSmR _
    have h2 : 1 + Su.e ≤ b := Nat.cast_le (α := ℝ).mp (by push_cast; exact h1)
    omega
  have hcount := Su.sec45_count hsc hsync S t t' b (2 ^ kK0) Dthr' ex cls_raw hS hS2 htL
    hint hclsok hnum hPK hD0
  have hbe : b - Su.e ≤ n := le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) Su.m_le_card)
  set x := n - (b - Su.e)
  have hxR : (x : ℝ) = N - (Su.m - B0 - Su.e) := by
    have : Su.e ≤ b := by omega
    simp only [x]; push_cast [Nat.cast_sub hbe, Nat.cast_sub this]; rw [hbR]
  have hc_eq : ((n - Su.m : ℕ) : ℝ) = N - Su.m := Nat.cast_sub Su.m_le_card
  have hxle : (x : ℝ) ≤ (1 / 2 + 2 * ε0) * N := by
    have hNm : N - Su.m = c * N := by simp only [c]; rw [hc_eq]; exact (div_mul_cancel₀ _ hNpos.ne').symm
    have hcN : c * N ≤ (1 / 2 + ηh) * N := mul_le_mul_of_nonneg_right hc_hi hNpos.le
    have hη_ε0 : ηh ≤ ε0 / 20 := by
      have : (1 : ℝ) / 2 ^ 30 ≤ (1 / 512) / 20 := by norm_num
      exact hηh_le.trans this
    have hηN' : ηh * N ≤ (ε0 / 20) * N := mul_le_mul_of_nonneg_right hη_ε0 hNpos.le
    have h1 : (1 : ℝ) ≤ (9 / 10 : ℝ) * ε0 * N := by
      have hmul : ηh * N ≤ (1 / (2 : ℝ) ^ 30) * N := mul_le_mul_of_nonneg_right hηh_le hNpos.le
      have hN2048 : (2048 : ℝ) ≤ N := by linarith only [hηhN, hmul, show (2048 : ℝ) ≤ 1024 * (2 : ℝ) ^ 30 by norm_num]
      norm_num [ε0]; linarith only [hN2048]
    have hx_bd : (B0 : ℝ) + Su.e + ηh * N ≤ 2 * ε0 * N := by
      calc (B0 : ℝ) + Su.e + ηh * N
          ≤ (ε0 * N + 1) + ηh * N + ηh * N := add_le_add_left (add_le_add hB0R'.le heR) _
        _ = ε0 * N + 1 + 2 * (ηh * N) := by ring
        _ ≤ ε0 * N + (9 / 10 : ℝ) * ε0 * N + 2 * ((ε0 / 20) * N) :=
            add_le_add (add_le_add_right h1 _) (mul_le_mul_of_nonneg_left hηN' (by norm_num))
        _ = 2 * ε0 * N := by ring
    have hcsum : c * N ≤ (1 / 2 : ℝ) * N + ηh * N := by
      simpa only [add_mul] using hcN
    calc (x : ℝ) = N - Su.m + ((B0 : ℝ) + Su.e) := by rw [hxR]; ring
      _ = c * N + ((B0 : ℝ) + Su.e) := by rw [hNm]
      _ ≤ ((1 / 2 : ℝ) * N + ηh * N) + ((B0 : ℝ) + Su.e) := add_le_add_left hcsum _
      _ = (1 / 2 : ℝ) * N + ((B0 : ℝ) + Su.e + ηh * N) := by ring
      _ ≤ (1 / 2 : ℝ) * N + 2 * ε0 * N := add_le_add_right hx_bd _
      _ = (1 / 2 + 2 * ε0) * N := by ring
  have hch : 2 * Nat.choose x 2 ≤ x * x := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hcountR : 2 * (t : ℝ) ≤ (x : ℝ) * x + (2 : ℝ) ^ kK0 * (N * Dthr') := by
    have h1 : ((2 * t : ℕ) : ℝ) ≤ ((2 * Nat.choose x 2 + 2 ^ kK0 * (n * Dthr') : ℕ) : ℝ) := by exact_mod_cast hcount
    have h2 : ((2 * Nat.choose x 2 : ℕ) : ℝ) ≤ (x : ℝ) * x := by exact_mod_cast hch
    push_cast at h1 h2; linarith only [h1, h2]
  have hxx : (x : ℝ) * x ≤ (1 / 2 + 2 * ε0) ^ 2 * N ^ 2 := by
    have := mul_le_mul hxle hxle (Nat.cast_nonneg _) (by positivity)
    linarith [show (1 / 2 + 2 * ε0) * N * ((1 / 2 + 2 * ε0) * N) = (1 / 2 + 2 * ε0) ^ 2 * N ^ 2 by ring]
  have hKD : (2 : ℝ) ^ kK0 * (N * Dthr') ≤ (3 / 1024) * N ^ 2 + (2 : ℝ) ^ kK0 * N := by
    have hK0 : (0 : ℝ) ≤ (2 : ℝ) ^ kK0 := by positivity
    have h1 : (2 : ℝ) ^ kK0 * (3 * ηh) = 3 / 1024 := by linarith only [hKηh]
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDthr'R hNpos.le) hK0
    have he : (2 : ℝ) ^ kK0 * (N * (3 * ηh * N + 1)) = ((2 : ℝ) ^ kK0 * (3 * ηh)) * N ^ 2 + (2 : ℝ) ^ kK0 * N := by ring
    rw [he, h1] at hm; exact hm
  have hKbig : (2 : ℝ) ^ kK0 + 2 ≤ (1 / 64) * N := by
    have h1 : (2 : ℝ) ^ (kK0 + 20) ≤ N :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by have := kηAExp_ge (kK0 + 10); omega)) hnR
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ kK0 := one_le_pow₀ (by norm_num)
    rw [pow_add] at h1; norm_num at h1; linarith
  have ht_lo : β * N ^ 2 - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have hsq_bd : (1 / 2 + 2 * ε0) ^ 2 < (1 / 4 + 1 / 64 : ℝ) := by norm_num [ε0]
  have hxx' : (x : ℝ) * x ≤ (1 / 4 + 1 / 64 : ℝ) * N ^ 2 := hxx.trans (mul_le_mul_of_nonneg_right hsq_bd.le (sq_nonneg N))
  have hKN : (2 : ℝ) ^ kK0 * N + 2 ≤ (1 / 64 : ℝ) * N ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hKbig hNpos.le
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hKbig, show (0 : ℝ) ≤ (2 : ℝ) ^ kK0 by positivity]
    linarith only [hm, hN1]
  have hβ_val : 2 * β = 5 / 16 := by norm_num [β]
  have htot : (1 / 4 + 1 / 64 + 3 / 1024 + 1 / 64 : ℝ) * N ^ 2 < (5 / 16 : ℝ) * N ^ 2 :=
    mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hNpos)
  have hβN : 2 * (β * N ^ 2) = (5 / 16 : ℝ) * N ^ 2 := by rw [← mul_assoc, hβ_val]
  have hlo : (5 / 16 : ℝ) * N ^ 2 - 2 < 2 * (t : ℝ) := by
    calc (5 / 16 : ℝ) * N ^ 2 - 2 = 2 * (β * N ^ 2 - 1) := by rw [← hβN]; ring
      _ < 2 * (t : ℝ) := mul_lt_mul_of_pos_left ht_lo (by norm_num)
  have hhi : 2 * (t : ℝ) ≤ (1 / 4 + 1 / 64 + 3 / 1024 + 1 / 64 : ℝ) * N ^ 2 - 2 := by
    calc 2 * (t : ℝ) ≤ (x : ℝ) * x + (2 : ℝ) ^ kK0 * (N * Dthr') := hcountR
      _ ≤ (1 / 4 + 1 / 64 : ℝ) * N ^ 2 + ((3 / 1024) * N ^ 2 + (2 : ℝ) ^ kK0 * N) :=
          add_le_add hxx' hKD
      _ = (1 / 4 + 1 / 64 + 3 / 1024 : ℝ) * N ^ 2 + ((2 : ℝ) ^ kK0 * N + 2) - 2 := by ring
      _ ≤ (1 / 4 + 1 / 64 + 3 / 1024 : ℝ) * N ^ 2 + (1 / 64 : ℝ) * N ^ 2 - 2 :=
          sub_le_sub_right (add_le_add_right hKN _) 2
      _ = (1 / 4 + 1 / 64 + 3 / 1024 + 1 / 64 : ℝ) * N ^ 2 - 2 := by ring
  exact (not_lt_of_ge (hhi.trans_lt (sub_lt_sub_right htot 2)).le) hlo


open Classical in
/-- Fixed near-`1/2` Case A check instantiated at `kKHalf` and `kηHalf = kKHalf + 10`. -/
theorem caseA_half (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    (Su : Setup δ) (J : ℕ) (S : Finset Q)
    (hs : (1 : ℝ) / 8 ≤ (S.card : ℝ) / Fintype.card Q)
    (hc_hi : (((Fintype.card Q - Su.m : ℕ) : ℝ) / Fintype.card Q) ≤ 1/2 + 1 / (2 : ℝ) ^ kηHalf)
    (hs_lo : 1 - 2 * ((S.card : ℝ) / Fintype.card Q) ≤ 1/2 + 2 * (1 / (2 : ℝ) ^ kηHalf))
    (hstrip : (Su.m : ℝ) - 2 * (S.card : ℝ) ≤ (1 / (2 : ℝ) ^ kηHalf) * Fintype.card Q)
    (hPbig : (2 : ℝ) ^ kKHalf * Fintype.card Q < Su.P)
    (he : (Su.e : ℝ) ≤ (1 / (2 : ℝ) ^ keExp kηHalf) * Fintype.card Q)
    (hB : (Su.B : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kηHalf) * (Fintype.card Q : ℝ) ^ 2)
    (hL : (Su.L : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kηHalf) * (Fintype.card Q : ℝ) ^ 2)
    (hP : (Su.P : ℝ) ≤ (1 / (2 : ℝ) ^ kMExp kηHalf) * (Fintype.card Q : ℝ) ^ 2)
    (hJ : 2 ^ (2 * kηAExp kηHalf + 9) ≤ J)
    (hJB : (2 : ℝ) ^ J * J * Su.B ≤ (1 / (2 : ℝ) ^ kJBExp kηHalf) * (Fintype.card Q : ℝ) ^ 2)
    (hn : 2 ^ (kηAExp kηHalf + 10) ≤ Fintype.card Q)
    (hS : ∀ w : List α, w.length ≤ ⌊(3 / 16 : ℝ) * (Fintype.card Q : ℝ) ^ 2⌋₊ → (img δ S w).card = S.card) :
    False := by
  have hηdef : kηHalf = kKHalf + 10 := rfl
  rw [hηdef] at hc_hi hs_lo hstrip he hB hL hP hJ hJB hn
  have hk0 : (22 + 3) * 2 ^ (2 * 22 + 2) ≤ kKHalf := kKHalf_ge
  clear hηdef
  generalize hk : kKHalf = k0 at hk0 hPbig hc_hi hs_lo hstrip he hB hL hP hJ hJB hn
  exact caseA_half_from k0 hk0 hsc hsync Su J S hs hc_hi hs_lo hstrip hPbig he hB hL hP hJ hJB hn hS

end CaseAB

end Cerny
