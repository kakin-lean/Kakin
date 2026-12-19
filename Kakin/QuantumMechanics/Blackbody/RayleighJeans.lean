/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, Samyak Rai
-/
module

public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Planck's law lies strictly below the Rayleigh–Jeans law (self-contained)

Self-contained port onto Mathlib of the core theorems from
`PhyslibAlpha.QuantumMechanics.Blackbody.RayleighJeans` (#1761), avoiding the
Physlib `Units` / `CanonicalEnsemble` dependency tree.

For a field mode of frequency `ν > 0` at temperature `T > 0` (with positive
constants `h, kB, c`):
- the quantized mean energy `ε / (exp (β ε) - 1)` is computed from the exact
  geometric and weighted geometric series over `ℕ`;
- because `exp x - 1 > x` for `x > 0`, it lies strictly below the classical
  equipartition energy `kB T`;
- consequently Planck's spectral radiance lies strictly below the
  Rayleigh–Jeans law `2 ν² kB T / c²`.
-/

@[expose] public section

namespace Kakin.BlackBody

open Real

/-- For `x > 0`, the Boltzmann factor `e^{-x}` has norm below one. -/
lemma exp_neg_lt_one {x : ℝ} (hx : 0 < x) : ‖exp (-x)‖ < 1 := by
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)

/-- The Boltzmann factor of the level `n` is the `n`-th power of that of the first level. -/
lemma exp_neg_mul_nat (b ε : ℝ) (n : ℕ) : exp (-b * (n * ε)) = exp (-(b * ε)) ^ n := by
  rw [← exp_natCast_mul]
  ring_nf

/-- The partition sum of the levels: `∑ e^{-β n ε} = (1 - e^{-β ε})⁻¹`. -/
lemma hasSum_exp_neg_levels {b ε : ℝ} (hb : 0 < b * ε) :
    HasSum (fun n : ℕ => exp (-b * (n * ε))) (1 - exp (-(b * ε)))⁻¹ := by
  simpa only [exp_neg_mul_nat] using hasSum_geometric_of_norm_lt_one (exp_neg_lt_one hb)

/-- The energy sum of the levels: `∑ n ε e^{-β n ε} = ε e^{-β ε} / (1 - e^{-β ε})²`. -/
lemma hasSum_energy_levels {b ε : ℝ} (hb : 0 < b * ε) :
    HasSum (fun n : ℕ => n * ε * exp (-b * (n * ε)))
      (ε * (exp (-(b * ε)) / (1 - exp (-(b * ε))) ^ 2)) := by
  convert (hasSum_coe_mul_geometric_of_norm_lt_one (exp_neg_lt_one hb)).mul_left ε using 2
  rw [exp_neg_mul_nat]
  ring

/-- The mean energy of the quantized oscillator equals `ε / (exp (b * ε) - 1)`. -/
lemma quantizedOscillator_meanEnergy_eq {b ε : ℝ} (hb : 0 < b * ε) :
    (ε * (exp (-(b * ε)) / (1 - exp (-(b * ε))) ^ 2)) / (1 - exp (-(b * ε)))⁻¹ =
      ε / (exp (b * ε) - 1) := by
  have h1 : 1 - exp (-(b * ε)) ≠ 0 := by
    have := exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
    linarith
  have h2 : exp (b * ε) - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hb)).ne'
  rw [exp_neg] at h1 ⊢
  field_simp

/-- The quantized mean energy `ε / (exp (ε / (kB * T)) - 1)` is strictly below `kB * T`. -/
lemma quantizedOscillator_meanEnergy_lt {ε kB T : ℝ}
    (hε : 0 < ε) (hkB : 0 < kB) (hT : 0 < T) :
    ε / (exp (ε / (kB * T)) - 1) < kB * T := by
  have hkT : 0 < kB * T := mul_pos hkB hT
  have hx : 0 < ε / (kB * T) := div_pos hε hkT
  have hexp : ε / (kB * T) < exp (ε / (kB * T)) - 1 := by
    have := add_one_lt_exp hx.ne'
    linarith
  have hden : 0 < exp (ε / (kB * T)) - 1 := lt_trans hx hexp
  rw [div_lt_iff₀ hden]
  calc
    ε = kB * T * (ε / (kB * T)) := by field_simp
    _ < kB * T * (exp (ε / (kB * T)) - 1) := mul_lt_mul_of_pos_left hexp hkT

/-- Planck's spectral radiance formula (in terms of `h, kB, c, ν, T`). -/
noncomputable def planckRadiance (h kB c ν T : ℝ) : ℝ :=
  2 * ν ^ 2 / c ^ 2 * ((h * ν) / (exp (h * ν / (kB * T)) - 1))

/-- The Rayleigh–Jeans spectral radiance `2 ν² kB T / c²`. -/
noncomputable def rayleighJeans (kB c ν T : ℝ) : ℝ :=
  2 * ν ^ 2 * kB * T / c ^ 2

/-- **Planck's law lies strictly below the Rayleigh–Jeans law** at every positive
frequency and positive temperature. -/
lemma spectralRadiance_lt_rayleighJeans {h kB c ν T : ℝ}
    (hh : 0 < h) (hkB : 0 < kB) (hc : 0 < c) (hν : 0 < ν) (hT : 0 < T) :
    planckRadiance h kB c ν T < rayleighJeans kB c ν T := by
  unfold planckRadiance rayleighJeans
  have hfac : 0 < 2 * ν ^ 2 / c ^ 2 := by positivity
  have hlt := quantizedOscillator_meanEnergy_lt (mul_pos hh hν) hkB hT
  calc
    2 * ν ^ 2 / c ^ 2 * (h * ν / (exp (h * ν / (kB * T)) - 1))
        < 2 * ν ^ 2 / c ^ 2 * (kB * T) := mul_lt_mul_of_pos_left hlt hfac
    _ = 2 * ν ^ 2 * kB * T / c ^ 2 := by ring

end Kakin.BlackBody
