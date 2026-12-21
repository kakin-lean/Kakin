/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib

/-!
# Le bit de l'horizon cosmologique coûte `ħH ln 2 / 2π`

Constantes `k_B, G, ħ, c > 0`, `H > 0`. Entropie `S(A) = k_B c³ A / (4 G ħ)`, aire d'un bit
`a₀ = 4 ℓ_P² log 2` avec `ℓ_P² = G ħ / c³` (donc `S(a₀) = k_B log 2`), température de
Gibbons–Hawking `T = ħ H / (2 π k_B)`. Même prémisse `hQ` (Landauer–Clausius) que `BitErasure`.

## Main results

* `chain_eq` : `k_B · T_GH · log 2 = H c³ a₀ / (8 π G)`.
* `clausius_density` : `T_GH · dS/dA = H c³ / (8 π G)`.
* `erase_bit_costs_horizonBitEnergy` : effacer un bit coûte au moins `H c³ a₀ / (8 π G)`.
* `erase_N_bits_cost` : `N` bits coûtent au moins `N` fois cette énergie.
* `horizonBitEnergy_formula` : cette énergie vaut `ħ H log 2 / (2 π)`.
-/

@[expose] public section

namespace NRS3QuantumInformation.HorizonCost
noncomputable def planckLen2 (G hbar c : ℝ) : ℝ := G * hbar / c ^ 3
noncomputable def bitArea (G hbar c : ℝ) : ℝ := 4 * planckLen2 G hbar c * Real.log 2
noncomputable def bhEntropy (kB G hbar c A : ℝ) : ℝ := kB * c ^ 3 * A / (4 * G * hbar)
noncomputable def tGH (kB hbar H : ℝ) : ℝ := hbar * H / (2 * Real.pi * kB)
noncomputable def horizonBitEnergy (G hbar c H : ℝ) : ℝ := H * c ^ 3 / (8 * Real.pi * G) * bitArea G hbar c

theorem bhEntropy_bitArea {kB G hbar c : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) : bhEntropy kB G hbar c (bitArea G hbar c) = kB * Real.log 2 := by
  unfold bhEntropy bitArea planckLen2; field_simp
theorem tGH_pos {kB hbar H : ℝ} (hkB : 0 < kB) (hhb : 0 < hbar) (hH : 0 < H) : 0 < tGH kB hbar H := by
  unfold tGH; positivity
theorem horizonBitEnergy_pos {G hbar c H : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (hH : 0 < H) : 0 < horizonBitEnergy G hbar c H := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold horizonBitEnergy bitArea planckLen2; positivity
/-- `k_B · T_GH · log 2 = H c³ a₀ / (8 π G)`. -/
theorem chain_eq {kB G hbar c H : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) : kB * tGH kB hbar H * Real.log 2 = horizonBitEnergy G hbar c H := by
  unfold tGH horizonBitEnergy bitArea planckLen2; field_simp; ring
/-- `T_GH · dS/dA = H c³ / (8 π G)` : relation de Clausius par unité d'aire. -/
theorem clausius_density {kB G hbar c H : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) : tGH kB hbar H * (kB * c ^ 3 / (4 * G * hbar)) = H * c ^ 3 / (8 * Real.pi * G) := by
  unfold tGH; field_simp; ring
/-- Effacer un bit de l'horizon coûte au moins `H c³ a₀ / (8 π G)`. -/
theorem erase_bit_costs_horizonBitEnergy {kB G hbar c H Q : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (hQ : tGH kB hbar H * bhEntropy kB G hbar c (bitArea G hbar c) ≤ Q) : horizonBitEnergy G hbar c H ≤ Q := by
  rw [bhEntropy_bitArea hkB hG hhb hc] at hQ
  have := chain_eq (H := H) hkB hG hhb hc
  linarith
/-- Effacer `N` bits coûte au moins `N` fois l'énergie d'un bit. -/
theorem erase_N_bits_cost {kB G hbar c H Q : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (N : ℕ) (hQ : tGH kB hbar H * bhEntropy kB G hbar c (N * bitArea G hbar c) ≤ Q) : (N : ℝ) * horizonBitEnergy G hbar c H ≤ Q := by
  have e : bhEntropy kB G hbar c (N * bitArea G hbar c) = N * bhEntropy kB G hbar c (bitArea G hbar c) := by
    unfold bhEntropy; ring
  rw [e, bhEntropy_bitArea hkB hG hhb hc] at hQ
  have : tGH kB hbar H * (N * (kB * Real.log 2)) = N * horizonBitEnergy G hbar c H := by
    rw [← chain_eq hkB hG hhb hc]; ring
  linarith
theorem horizonBitEnergy_mono {G hbar c H H' : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (h : H ≤ H') : horizonBitEnergy G hbar c H ≤ horizonBitEnergy G hbar c H' := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb : 0 ≤ bitArea G hbar c := by unfold bitArea planckLen2; positivity
  unfold horizonBitEnergy
  have : 0 ≤ c ^ 3 / (8 * Real.pi * G) := by positivity
  have h2 : H * c ^ 3 / (8 * Real.pi * G) ≤ H' * c ^ 3 / (8 * Real.pi * G) := by
    apply div_le_div_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_right h (by positivity)
  exact mul_le_mul_of_nonneg_right h2 hb

/-- Avec `H > 0` : l'énergie d'un bit de l'horizon est strictement positive et vaut `ħ H log 2 / (2 π)`. -/
theorem horizonBitEnergy_formula {kB G hbar c H : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (hH : 0 < H) :
    0 < horizonBitEnergy G hbar c H ∧
      horizonBitEnergy G hbar c H = hbar * H / (2 * Real.pi) * Real.log 2 := by
  refine ⟨horizonBitEnergy_pos hG hhb hc hH, ?_⟩
  rw [← chain_eq (kB := kB) hkB hG hhb hc]
  unfold tGH; field_simp

end NRS3QuantumInformation.HorizonCost
