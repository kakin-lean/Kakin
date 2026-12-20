# Kakin

[![CI](https://github.com/kakin-lean/Kakin/actions/workflows/ci.yml/badge.svg)](https://github.com/kakin-lean/Kakin/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.38.0--rc1-blue.svg)](https://leanprover.github.io/)
[![Mathlib](https://img.shields.io/badge/Mathlib-master_(weekly_bump)-2ea44f.svg)](https://github.com/leanprover-community/mathlib4)
[![Axioms](https://img.shields.io/badge/sorry_%7C_axiom-0_%7C_standard_only-brightgreen.svg)](scripts/CheckAxioms.lean)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**Welcome frontier physics & maths.**

Kakin is a Lean 4 library of formalized mathematics and mathematical physics, built directly on
unmodified [Mathlib](https://github.com/leanprover-community/mathlib4).

It exists for a simple reason: **mathematical physics is mathematics.** A theorem proved in Lean 4
on top of Mathlib should be judged by whether it compiles cleanly, uses only standard axioms, and
says what it claims — not excluded because its subject happens to be physics.

## Library Contents (157 modules)

Every library module lives under [`Kakin/`](Kakin/). The core library (134 files) is imported
directly from [`Kakin.lean`](Kakin.lean); the 23 standalone `NavaRobertsonIndependent` modules live
under [`Kakin/NavaRobertsonIndependent/`](Kakin/NavaRobertsonIndependent/) and build independently
to avoid declaration-name collisions with `AntiGodelCompleteness` and `NRS3QuantumInformation`.

| Area | Path | Modules | Scope |
| --- | --- | ---: | --- |
| **Condensed Matter** | [`Kakin/CondensedMatter/`](Kakin/CondensedMatter/) | 55 | Crystal symmetry, point groups, Følner sequences, Bloch theory, quasi-local Gibbs & invariant states, tight-binding chains, current/velocity bands, Mandelstam–Tamm |
| **Probabilistic Theory & C*-Algebras** | [`Kakin/ProbabilisticTheory/`](Kakin/ProbabilisticTheory/) | 26 | States, channels, covariance forms, GNS construction, quasi-local algebra nets, state/vector/density uncertainty |
| **Nava–Robertson Independent** | [`Kakin/NavaRobertsonIndependent/`](Kakin/NavaRobertsonIndependent/) | 23 | Standalone constructive chain (`D0_Habitat` through `D37f_LightCone`): path graphs, Fiedler variance, Szegő & monotonicity, closed-surface transport, handle graphs, NRS angle & light cone |
| **Quantum Information & Boundaries** | [`Kakin/NRS3QuantumInformation/`](Kakin/NRS3QuantumInformation/), [`Kakin/NRS3Bekenstein/`](Kakin/NRS3Bekenstein/) | 12 | Bit erasure, bit threshold, coherence constant, cut & horizon cost, Gołąb orbit stability, Bekenstein bound, boundary bits, operational limits, cosmological constant |
| **Analysis, Linear Algebra & Math** | [`Kakin/Analysis/`](Kakin/Analysis/), [`Kakin/LinearAlgebra/`](Kakin/LinearAlgebra/), [`Kakin/Mathematics/`](Kakin/Mathematics/) | 9 | Gram pairs, `LinearPMap` uncertainty, Z₂ transfer matrices, complex hyperbolic periods, sphere curvature, spectral gaps, positive duals & strong units |
| **Quantum Mechanics & Particles** | [`Kakin/QuantumMechanics/`](Kakin/QuantumMechanics/), [`Kakin/Particles/`](Kakin/Particles/) | 8 | Mandelstam–Tamm (1945), Cramér–Rao, Penrose (1996) speed limit, blackbody Rayleigh–Jeans, QED gamma matrices |
| **Geometry, Relativity & LQG** | [`Kakin/Geometry/`](Kakin/Geometry/), [`Kakin/Relativity/`](Kakin/Relativity/), [`Kakin/NRS3Rovelli/`](Kakin/NRS3Rovelli/) | 11 | Lorentzian manifold horizon bit energy, Einstein coupling from bit, minimal Dirac dimension, Pauli anticommutation, LQG area spectrum, puncture entropy, link puncture, ceiling & open-cube bridge |
| **Physlib Ports** | [`Kakin/Physlib/`](Kakin/Physlib/) | 6 | Attributed Apache 2.0 ports of Kronecker delta, Levi-Civita, Pauli matrices, finite-target Hilbert spaces, and tight-binding basics |
| **Combinatorics** | [`Kakin/Combinatorics/`](Kakin/Combinatorics/) | 3 | Simple graph adjacency matrices, box products, coloring-sign spectral gaps |
| **Completeness & Szegő** | [`Kakin/AntiGodelCompleteness/`](Kakin/AntiGodelCompleteness/), [`Kakin/AntiGodelCompleteness.lean`](Kakin/AntiGodelCompleteness.lean) | 3 | Elementary algebraic monotonicity and Szegő bounds (zero `set_option`) |
| **Core** | [`Kakin/Basic.lean`](Kakin/Basic.lean) | 1 | Shared Apache 2.0 base module |

## The Merge Rule

A contribution is merged when it passes two filters (details in [CONTRIBUTING.md](CONTRIBUTING.md)):

1. **Automated CI ([`ci.yml`](.github/workflows/ci.yml)).**
   - Builds with `lake build --wfail` (zero warnings, zero `sorry`).
   - Uses no `set_option`.
   - Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
     `Quot.sound`), verified by [`scripts/CheckAxioms.lean`](scripts/CheckAxioms.lean).
2. **Adversarial Statement Review (AI-driven).**
   - An AI reviewer (Claude or Antigravity) checks five fixed criteria defined in
     [CONTRIBUTING.md](CONTRIBUTING.md): exact match between name/docstring and statement,
     non-vacuous hypotheses, fidelity to cited definitions, sound physics, and verified sources.
   - Compiling proves that a theorem follows from its definitions; the review checks that the
     definitions and the statement are the right ones.

## Using Kakin

Add it to the `lakefile.toml` of your project:

```toml
[[require]]
name = "Kakin"
git = "https://github.com/kakin-lean/Kakin"
rev = "main"
```

Kakin tracks Mathlib's `master` branch. The exact commit is pinned in `lake-manifest.json`, and
[`update-mathlib.yml`](.github/workflows/update-mathlib.yml) advances it weekly after building the
entire library and running the axiom audit.

## Building Locally

```sh
lake exe cache get   # download Mathlib's compiled files
lake build --wfail
lake env lean --run scripts/CheckAxioms.lean
```

## Contributing & Attribution

See [CONTRIBUTING.md](CONTRIBUTING.md). Material from Mathlib,
[Physlib](https://github.com/leanprover-community/physlib), PhyslibAlpha, or
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) can be brought in with attribution under
Apache 2.0-compatible terms.

## License

Apache 2.0, as Mathlib, Physlib, and Tau Ceti. See [LICENSE](LICENSE).
