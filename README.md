# Explicit Asymptotic Upper Bound for Černý's Reset Threshold (`C_106a`)

Lean 4.36.0 / Mathlib v4.36.0 formalization proving that the worst-case reset
threshold `Cerny.Rmax n` of `n`-state synchronizing deterministic automata
satisfies

```lean
Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop ≤ 1 / 8 - c0
```

where `c0 = 1 / (2 : ℝ) ^ c0Exp > 0` is an explicitly defined dyadic rational
(exponent `c0Exp : ℕ` given by closed-form recursion in
`upper-bound-lean/Cerny/Bound.lean`). No ultrafilters or compactness are used
in the asymptotic-to-finite bridge. The qualitative corollary
`Cerny.limsup_Rmax_lt` (`< 1/8`) follows from `c0_pos`.

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for context,
upstream provenance, structure, build commands, and metadata. License:
Apache-2.0 (see [`LICENSE`](LICENSE) and
[`upper-bound-lean/NOTICE.md`](upper-bound-lean/NOTICE.md)).
