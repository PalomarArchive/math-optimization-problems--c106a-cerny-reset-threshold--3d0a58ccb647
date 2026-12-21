module
public import Mathlib

@[expose] public section

/-!
# Explicit asymptotic upper bound for Černý's reset threshold

For every `n`, `Cerny.Rmax n` is the largest reset threshold of an `n`-state synchronizing
deterministic automaton over any alphabet. This module states the explicit quantitative bound
`limsup Rmax(n) / n³ ≤ 1/8 - c0`, where `c0 = 1 / 2 ^ c0Exp > 0` is an explicitly defined
dyadic rational.
-/

open Filter

namespace Cerny

variable {Q α : Type*}

/-- The state reached from `q` after reading the word `w` (words act on the right). -/
def run (δ : Q → α → Q) (q : Q) (w : List α) : Q := w.foldl δ q

/-- `w` is a reset word: it sends all states to one state. -/
def IsReset (δ : Q → α → Q) (w : List α) : Prop := ∀ p q, run δ p w = run δ q w

/-- The automaton is synchronizing. -/
def Synchronizing (δ : Q → α → Q) : Prop := ∃ w, IsReset δ w

/-- The reset threshold: the least length of a reset word (`0` if none). -/
noncomputable def rt {Q α : Type*} (δ : Q → α → Q) : ℕ := by
  classical
  exact if h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ IsReset δ w then Nat.find h else 0

/-- `Rmax n`: the largest reset threshold of an `n`-state synchronizing automaton (alphabet in `Type`). -/
noncomputable def Rmax (n : ℕ) : ℕ :=
  sSup {ℓ | ∃ (α : Type) (δ : Fin n → α → Fin n), Synchronizing δ ∧ rt δ = ℓ}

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

/-- Parametric 9-step dyadic time-scale ladder (`b_i = 1 / 2 ^ (bExpFrom k0 i)`). -/
def bExpFrom (k0 : ℕ) : ℕ → ℕ
  | 0 => k0 + 30
  | i + 1 => max (2 * bExpFrom k0 i + 9) (kPsi (bExpFrom k0 i + 8))

/-- Parametric explicit gap exponent. -/
def c0ExpFrom (k0 : ℕ) : ℕ := kgExp (bExpFrom k0 8 + 8) + 3

/-- Parametric explicit positive gap. -/
noncomputable def c0From (k0 : ℕ) : ℝ := 1 / (2 : ℝ) ^ c0ExpFrom k0

/-- Explicit exponent for the final gap `c0 = 1 / 2 ^ c0Exp`. -/
def c0Exp : ℕ := c0ExpFrom kKHalf

/-- The explicit positive gap `c0 = 1 / 2 ^ c0Exp`. -/
noncomputable def c0 : ℝ := c0From kKHalf

/-- Explicit asymptotic upper bound: `limsup Rmax(n) / n³ ≤ 1/8 - 1 / 2 ^ c0Exp`. -/
theorem limsup_Rmax_le_explicit :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop ≤ 1 / 8 - c0 := by
  sorry

end Cerny
