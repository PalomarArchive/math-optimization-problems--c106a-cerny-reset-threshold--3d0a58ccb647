module
public import Cerny.Defs
public import Cerny.Bound

@[expose] public section

/-!
# Explicit asymptotic upper bound for Černý's reset threshold

For every `n`, `Cerny.Rmax n` is the largest reset threshold of an `n`-state synchronizing
deterministic automaton over any alphabet. This module states the explicit quantitative bound
`limsup Rmax(n) / n³ ≤ 1/8 - c0`, where `c0 = 1 / 2 ^ c0Exp > 0` is a computable dyadic
rational defined in `Cerny.Bound`.
-/

open Filter

namespace Cerny

/-- Explicit asymptotic upper bound: `limsup Rmax(n) / n³ ≤ 1/8 - 1 / 2 ^ c0Exp`. -/
theorem limsup_Rmax_le_explicit :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop ≤ 1 / 8 - c0 := by
  sorry

end Cerny
