# Notice and Attribution

This package is licensed under the Apache License, Version 2.0 (see `../LICENSE`,
which reproduces the unmodified Apache-2.0 license text shipped by the upstream
repository; the upstream repository contains no `NOTICE` file).

## Upstream Material

- **Project**: `cerny-conjecture/lean` (Lean 4 formalization of `[Gu2026]`)
- **Author**: A. Gu (2026)
- **Paper**: A. Gu, *Reset thresholds of synchronizing automata are at most
  $(\frac18 - \delta)n^3$*, Zenodo (14 Dec 2026),
  <https://doi.org/10.5281/zenodo.25196201>
- **Source**: <https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/09e46014c5e1c9388ea591b0a5da7dc595f62f40/cerny-conjecture/lean>
  (commit `09e46014c5e1c9388ea591b0a5da7dc595f62f40`)
- **Finite core (19 modules)**:
  `Cerny/{Basic,Calc18,Chain,Choose,Clique,CliqueCore,Closure,Defs,Degree,FirstHalf,General,Ranks,Relations,Return,Sec21,Section45,Section6,ShortWord,Spectral}.lean`,
  reused for Lean `v4.36.0` with `module` headers.
- **Adapted lemmas in `Cerny/ExplicitCore.lean`**:
  incorporates adapted code for `Mdeg_le`, `round_core`, `lam_bound`,
  `sum_card_sdiff_le` (from `Sec21Asymp`), `integral_gc_mono`, `sum_steps`,
  `sum_steps_pen`, `integral_gc_close` (from `Sum18`), and
  `two_mul_le_pairsE_of_incomp` (from `TauB`).

## Modifications

Copyright 2026 G. Du, prepared with automated tooling assistance.

- Replaced the 11 upstream ultrafilter/compactness modules (`AsymBase`,
  `SetupSeq`, `Sec21Asymp`, `Half`, `Asym2`, `TauA`, `TauB`, `Tau`, `Sum18`,
  `Final18`, `Main18`) with three finitary explicit-threshold modules:
  `Cerny/Bound.lean`, `Cerny/ExplicitCore.lean`, and `Cerny/ExplicitMain.lean`.
- Added Lean `v4.36.0` `Challenge.lean` / `Solution.lean` / `comparator.json` /
  `formalization.yaml` packaging.
