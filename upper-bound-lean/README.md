# Explicit Asymptotic Upper Bound for Černý's Reset Threshold (`C_106a`)

Lean 4.36.0 / Mathlib v4.36.0 formalization proving that the worst-case reset
threshold `Cerny.Rmax n` of `n`-state synchronizing deterministic automata
satisfies

```lean
Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ) ^ 3) atTop ≤ 1 / 8 - c0
```

where `c0 = 1 / (2 : ℝ) ^ c0Exp > 0` is an explicitly defined dyadic rational
(exponent `c0Exp : ℕ` given by closed-form recursion in `Cerny/Bound.lean`).
The qualitative corollary `Cerny.limsup_Rmax_lt` (`< 1/8`) follows in one line
from `c0_pos`.

Note on magnitude: `c0Exp` is built from a 9-step iterated exponential dyadic
tower (`bExp`), including a fixed near-`1/2` spectral exponent
`kKHalf = 25 * 2 ^ 46`. `c0` is far below floating-point resolution; the bound
is numerically indistinguishable from `1/8`.

## Context and Comparison with Known Bounds

For the worst-case reset threshold $R_n$ of an $n$-state synchronizing
deterministic automaton (`teorth/optimizationproblems` constant `106a`), Černý's
conjecture (1964) asserts $R_n = (n - 1)^2$ ($C_{106a} = 0$). Published upper
bounds include $(n^3 - n)/6$ (Frankl 1982; Pin 1983, constant $1/6$),
$\approx 0.1664\,n^3$ (Szykuła 2018), and
$(\frac{7}{48} + \frac{15625}{798768}) n^3 \approx 0.1654\,n^3$ (Shitov 2019).
The upstream formalization `[Gu2026]` established the qualitative bound
$C_{106a} < 1/8$ (unspecified $\delta > 0$) using ultrafilters/compactness.
This package replaces that asymptotic bridge with an explicit tower-scale
dyadic rational `c0 = 1 / 2^c0Exp > 0`.

## Provenance and Modifications (Apache-2.0 §4(b))

Adapts the Apache-2.0 `cerny-conjecture` Lean 4 formalization (`[Gu2026]`):

- `[Gu2026]` A. Gu, *Reset thresholds of synchronizing automata are at most
  $(\frac18-\delta)n^3$*, Zenodo (14 Dec 2026),
  <https://doi.org/10.5281/zenodo.25196201>;
  paper at `8de96b397df3a1233734d6718872470f262b1a76`;
  Lean 4 formalization at `09e46014c5e1c9388ea591b0a5da7dc595f62f40`
  (<https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/09e46014c5e1c9388ea591b0a5da7dc595f62f40/cerny-conjecture/lean>),
  originally targeting Lean `v4.35.0-rc4`.

Modifications in this package:

1. Retargeted to Lean `v4.36.0` / Mathlib `v4.36.0` with `module` headers and
   `Challenge.lean` / `Solution.lean` entrypoints.
2. Reused the 19 finite core modules (`Basic`, `Calc18`, `Chain`, `Choose`,
   `Clique`, `CliqueCore`, `Closure`, `Defs`, `Degree`, `FirstHalf`, `General`,
   `Ranks`, `Relations`, `Return`, `Sec21`, `Section45`, `Section6`,
   `ShortWord`, `Spectral`) updated to Lean `v4.36.0` `module` packaging.
3. Replaced the 11 ultrafilter/compactness modules (`AsymBase`, `SetupSeq`,
   `Sec21Asymp`, `Half`, `Asym2`, `TauA`, `TauB`, `Tau`, `Sum18`, `Final18`,
   `Main18`) with `Cerny/Bound.lean`, `Cerny/ExplicitCore.lean`, and
   `Cerny/ExplicitMain.lean`. `Cerny/ExplicitCore.lean` incorporates adapted
   lemma proofs from upstream `Sec21Asymp`, `Sum18`, and `TauB` (primed copies
   listed in its header docstring), removing all `Ultrafilter`, `exists_ulim`,
   and `isCompact_Icc` usage.

See `../LICENSE`, `NOTICE.md`, and `formalization.yaml` (including authorship
and automated-tooling disclosure).

## Structure

- `Cerny/Defs.lean`: Core definitions (`run`, `IsReset`, `Synchronizing`, `rt`, `Rmax`).
- `Cerny/Bound.lean`: Dyadic tower exponents (`kgExp`..`kPsi`, `kKHalf`, `kηHalf`, `bExp`, `c0Exp`, `c0`, `c0_pos`, `c0_lt_eighth`).
- `Cerny/ExplicitCore.lean`: Finitary `sec21_explicit_from`, `sec21_explicit`, `setup_explicit`, `deg2_explicit`, `spectral_classes_dyadic`, `caseA_explicit`, `caseB_explicit`, `step_unif_explicit`, `caseA_half_from`, and `caseA_half`.
- `Cerny/ExplicitMain.lean`: `contra_I_explicit`, `contra_mid_explicit`, `contra_half_explicit`, `cerny_main_explicit`, `Rmax_bound_explicit`, `limsup_Rmax_le_explicit`, and `limsup_Rmax_lt`.
- `Challenge.lean`: Standalone target statement `Cerny.limsup_Rmax_le_explicit` (`sorry`-stub by design; imports only `Mathlib` and inlines the definitions from `Cerny/Defs.lean` and `Cerny/Bound.lean`).
- `Solution.lean` / `Cerny.lean`: Identical proof entry points importing `Cerny.ExplicitMain`.

## Build and Verification

```sh
lake exe cache get
lake build Challenge Solution
```

`lakefile.toml` sets `maxHeartbeats = 0`. `Solution.lean` and its dependency
closure contain no `sorry`, `native_decide`, or custom axioms;
`#print axioms Cerny.limsup_Rmax_le_explicit` reports only
`[propext, Classical.choice, Quot.sound]`.

## License

Apache License 2.0 (`../LICENSE`); see `NOTICE.md` for attribution.
