module
public import Mathlib

@[expose] public section

/-!
# Core definitions for Černý's conjecture
-/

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

end Cerny
