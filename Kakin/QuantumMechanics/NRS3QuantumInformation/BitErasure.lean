/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib

/-!
# Le bit de Bekenstein et son coût de Landauer

Le bit de Bekenstein est le quantum d'aire `bitArea = 4 ℓ² log 2` (même formule que
`minkowskiFiberArea` de `nrs3-horizonte-bits`) ; l'entropie de Bekenstein–Hawking en unités de
`k_B` est `A / (4 ℓ²)`, donc un bit porte exactement `log 2`.

La prémisse `hQ` est le principe de Landauer sous forme de Clausius : la chaleur `Q` cédée au bain
vérifie `T · (k_B · entropie perdue) ≤ Q`. C'est la conclusion de `MState.landauer_temperature`
(`nrs3-landauer-carnot`) ; elle est la donnée d'entrée des théorèmes, ce qui garde le module sur Mathlib seul.

## Main results

* `bit_entropy_eq_log2` : `S(bitArea) = log 2`.
* `bits_of_N_bitAreas` : `N` quanta d'aire = `N` bits.
* `erase_bit_costs_landauer` : effacer un bit coûte au moins `k_B T log 2`.
* `erase_N_bits_costs_N_landauer` : effacer `N` bits coûte au moins `N` unités de Landauer.
-/

@[expose] public section

namespace NRS3QuantumInformation.BitErasure
noncomputable def bitArea (lp : ℝ) : ℝ := 4 * lp ^ 2 * Real.log 2
noncomputable def bekensteinEntropy (A lp : ℝ) : ℝ := A / (4 * lp ^ 2)
noncomputable def boundaryBits (A lp : ℝ) : ℝ := A / bitArea lp
noncomputable def landauerUnit (kB T : ℝ) : ℝ := kB * T * Real.log 2

theorem bitArea_pos {lp : ℝ} (hlp : lp ≠ 0) : 0 < bitArea lp := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2); unfold bitArea; positivity
/-- Un bit de Bekenstein porte exactement l'entropie `log 2`. -/
theorem bit_entropy_eq_log2 {lp : ℝ} (hlp : lp ≠ 0) : bekensteinEntropy (bitArea lp) lp = Real.log 2 := by
  unfold bekensteinEntropy bitArea; field_simp
theorem entropy_eq_bits_mul_log2 {A lp : ℝ} (hlp : lp ≠ 0) : bekensteinEntropy A lp = boundaryBits A lp * Real.log 2 := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold bekensteinEntropy boundaryBits bitArea; field_simp
/-- `N` quanta d'aire valent `N` bits. -/
theorem bits_of_N_bitAreas {lp : ℝ} (hlp : lp ≠ 0) (N : ℕ) : boundaryBits (N * bitArea lp) lp = N := by
  have := bitArea_pos hlp
  unfold boundaryBits; field_simp
/-- Effacer un bit coûte au moins une unité de Landauer, `k_B T log 2`. -/
theorem erase_bit_costs_landauer {kB T lp Q : ℝ} (hlp : lp ≠ 0) (hQ : T * (kB * bekensteinEntropy (bitArea lp) lp) ≤ Q) : landauerUnit kB T ≤ Q := by
  rw [bit_entropy_eq_log2 hlp] at hQ; unfold landauerUnit; linarith
theorem erase_boundary_costs_bits_landauer {kB T lp A Q : ℝ} (hlp : lp ≠ 0) (hQ : T * (kB * bekensteinEntropy A lp) ≤ Q) : boundaryBits A lp * landauerUnit kB T ≤ Q := by
  rw [entropy_eq_bits_mul_log2 hlp] at hQ; unfold landauerUnit; linarith
/-- Effacer `N` bits coûte au moins `N` unités de Landauer. -/
theorem erase_N_bits_costs_N_landauer {kB T lp Q : ℝ} (hlp : lp ≠ 0) (N : ℕ) (hQ : T * (kB * bekensteinEntropy (N * bitArea lp) lp) ≤ Q) : (N : ℝ) * landauerUnit kB T ≤ Q := by
  have := erase_boundary_costs_bits_landauer hlp hQ
  rwa [bits_of_N_bitAreas hlp] at this
theorem erase_cost_pos {kB T lp A : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hlp : lp ≠ 0) (hA : 0 < A) : 0 < boundaryBits A lp * landauerUnit kB T := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2); have := bitArea_pos hlp
  unfold boundaryBits landauerUnit; positivity
end NRS3QuantumInformation.BitErasure
