/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib

/-!
# Coût d'effacement d'une coupe de frontière

Une coupe de `dy · dz · k` bits de frontière porte l'entropie `(dy · dz · k) · log 2` (même
définition que `transverseEntropy` de `nrs3-horizonte-bits`) ; l'entropie du cube de de Sitter
`dy · dz · (k · log M)` la majore dès que `2 ≤ M`. Effacer la coupe coûte `N` unités de Landauer.

## Main results

* `erase_eq_kT_entropy` : coût d'effacement = `k_B · T · entropie`.
* `one_bit_one_landauer` : un bit au moins ⇒ coût ≥ une unité de Landauer.
* `horizon_ge_bits` : entropie des bits ≤ entropie du cube de de Sitter.
* `eraseCost_le_horizon` : coût d'effacement ≤ `k_B · T ·` entropie du cube.
* `landauer_le_cost_le_horizon` : une unité de Landauer ≤ coût ≤ borne de l'horizon.
-/

@[expose] public section

namespace NRS3QuantumInformation.CutCost
noncomputable def landauerUnit (kB T : ℝ) : ℝ := kB * T * Real.log 2
noncomputable def transverseEntropy (dy dz k : ℕ) : ℝ := ((dy * dz * k : ℕ) : ℝ) * Real.log 2
noncomputable def cubeEntropy (dy dz M k : ℕ) : ℝ := (dy : ℝ) * dz * (k * Real.log M)
noncomputable def eraseCost (kB T : ℝ) (dy dz k : ℕ) : ℝ := ((dy * dz * k : ℕ) : ℝ) * landauerUnit kB T
/-- Le coût d'effacement est `k_B · T ·` l'entropie de la coupe. -/
theorem erase_eq_kT_entropy (kB T : ℝ) (dy dz k : ℕ) : eraseCost kB T dy dz k = kB * T * transverseEntropy dy dz k := by
  unfold eraseCost landauerUnit transverseEntropy; ring
/-- Un bit au moins ⇒ le coût dépasse une unité de Landauer. -/
theorem one_bit_one_landauer {kB T : ℝ} {dy dz k : ℕ} (hkB : 0 < kB) (hT : 0 < T) (hy : 1 ≤ dy) (hz : 1 ≤ dz) (hk : 1 ≤ k) : landauerUnit kB T ≤ eraseCost kB T dy dz k := by
  have hu : 0 < landauerUnit kB T := by unfold landauerUnit; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have hn : (1:ℝ) ≤ ((dy*dz*k : ℕ):ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold eraseCost; nlinarith
theorem eraseCost_pos {kB T : ℝ} {dy dz k : ℕ} (hkB : 0 < kB) (hT : 0 < T) (hy : 1 ≤ dy) (hz : 1 ≤ dz) (hk : 1 ≤ k) : 0 < eraseCost kB T dy dz k := by
  have hu : 0 < landauerUnit kB T := by unfold landauerUnit; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have := one_bit_one_landauer hkB hT hy hz hk; linarith
theorem eraseCost_mono {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (dy dz : ℕ) {k k' : ℕ} (h : k ≤ k') : eraseCost kB T dy dz k ≤ eraseCost kB T dy dz k' := by
  have hu : 0 < landauerUnit kB T := by unfold landauerUnit; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  unfold eraseCost
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left _ h) hu.le
theorem eraseCost_add (kB T : ℝ) (dy dz k k' : ℕ) : eraseCost kB T dy dz (k + k') = eraseCost kB T dy dz k + eraseCost kB T dy dz k' := by
  unfold eraseCost; push_cast; ring
/-- L'entropie du cube de de Sitter majore celle des bits de la coupe. -/
theorem horizon_ge_bits {dy dz M k : ℕ} (hM : 2 ≤ M) : transverseEntropy dy dz k ≤ cubeEntropy dy dz M k := by
  have hl : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have h0 : (0:ℝ) ≤ (dy:ℝ)*dz*k := by positivity
  unfold transverseEntropy cubeEntropy; push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl h0]
/-- Le coût d'effacement est majoré par `k_B · T ·` l'entropie du cube. -/
theorem eraseCost_le_horizon {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) {dy dz M k : ℕ} (hM : 2 ≤ M) : eraseCost kB T dy dz k ≤ kB * T * cubeEntropy dy dz M k := by
  rw [erase_eq_kT_entropy]
  exact mul_le_mul_of_nonneg_left (horizon_ge_bits hM) (by positivity)

/-- Avec au moins un bit : une unité de Landauer ≤ coût d'effacement de la coupe ≤ `k_B · T ·` entropie du cube. -/
theorem landauer_le_cost_le_horizon {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) {dy dz M k : ℕ} (hM : 2 ≤ M)
    (hy : 1 ≤ dy) (hz : 1 ≤ dz) (hk : 1 ≤ k) :
    landauerUnit kB T ≤ eraseCost kB T dy dz k ∧
      eraseCost kB T dy dz k ≤ kB * T * cubeEntropy dy dz M k :=
  ⟨one_bit_one_landauer hkB hT hy hz hk, eraseCost_le_horizon hkB hT hM⟩

end NRS3QuantumInformation.CutCost
