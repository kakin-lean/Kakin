/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Large-diameter chord limit (`n * sin (a / n) → a`)

Ported from Tau Ceti PRs #59185 (`Sinc`) and #59937 (`SphereCurvature`) to pure Mathlib.

Proves that the chord step `n * sin (a / n)` converges to `a` as `n → ∞`, without any
Tau Ceti dependencies.

## Main results

* `Kakin.tendsto_nat_mul_sin_div`: `Tendsto (fun n : ℕ => (n : ℝ) * sin (a / n)) atTop (𝓝 a)`.
* `Kakin.sphereChordStep`: `n * sin (a / n)`.
* `Kakin.tendsto_sphereChordStep`: `Tendsto (fun n : ℕ => sphereChordStep n a) atTop (𝓝 a)`.
-/

@[expose] public section

namespace Kakin

open Real Filter

open scoped Topology

/-- Chord step: `n` times the sine of the `a / n` arc. -/
noncomputable def sphereChordStep (n : ℕ) (a : ℝ) : ℝ := (n : ℝ) * sin (a / (n : ℝ))

/-- `n * sin (a / n)` tends to `a` as `n → ∞`. -/
lemma tendsto_nat_mul_sin_div (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * sin (a / (n : ℝ))) atTop (𝓝 a) := by
  have hdiv : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsinc : Tendsto (fun n : ℕ => a * sinc (a / (n : ℝ))) atTop (𝓝 (a * 1)) :=
    tendsto_const_nhds.mul ((continuous_sinc.tendsto 0).comp hdiv |>.trans_eq (by rw [sinc_zero]))
  rw [mul_one] at hsinc
  refine hsinc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases ha : a = 0
  · simp [ha]
  · have han : a / (n : ℝ) ≠ 0 := div_ne_zero ha hn0
    rw [sinc_of_ne_zero han]
    field_simp [hn0, ha]

/-- The chord step recovers the arc `a` for large `n`. -/
lemma tendsto_sphereChordStep (a : ℝ) :
    Tendsto (fun n : ℕ => sphereChordStep n a) atTop (𝓝 a) :=
  tendsto_nat_mul_sin_div a

end Kakin
