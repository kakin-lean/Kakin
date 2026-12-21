/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib
public import Kakin.QuantumMechanics.NRS3QuantumInformation.BitThreshold
public import Kakin.QuantumMechanics.NRS3QuantumInformation.Golab.Hexagon
public import Kakin.QuantumMechanics.NRS3QuantumInformation.Golab.OrbitStability

/-!
# Gołąb et la porte `d ≥ 4` : le `4` du carré est le `4` de la constante de cohérence

Trois énoncés déjà démontrés, chacun sur Mathlib seul, portent le même nombre `4` :

* Gołąb : pour la norme du carré, `π_sq = sqPerimeter / 2 = 4` (`NRS3Golab.sqPi_eq_four`) ;
* Ehrenfest : une orbite circulaire est stable si et seulement si `d < 4`
  (`NRS3Golab.stable_iff`) ;
* Cohérence : `C_M(d) = C_N(d)² − 1 > 0` si et seulement si `d ≥ 4` (`BitThreshold.gate_iff`).

Ce module les relie : la porte `C_M(d) > 0` est ouverte exactement lorsque `d ≥ π_sq`, et
exactement lorsque l'orbite circulaire n'est plus stable. Les trois restent des théorèmes
indépendants ; le lien est une équivalence de prédicats, sans hypothèse supplémentaire.

## Main results

* `gate_iff_sqPi_le` : pour `d ≥ 2`, `0 < C_M(d) ↔ π_sq ≤ d`.
* `gate_iff_not_stable` : pour `d ≥ 2` et une orbite circulaire, `0 < C_M(d) ↔ ¬ (G'(r₀) < 0)`.
* `allStable_iff_gate_closed` : pour `d ≥ 3`, toutes les orbites circulaires sont stables si et
  seulement si la porte est fermée.
* `golab_gate` : les trois équivalences et le nombre de bits en une conjonction.
-/

@[expose] public section

namespace NRS3QuantumInformation.GolabGate

open NRS3QuantumInformation.BitThreshold NRS3Golab

/-- La porte `C_M(d) > 0` est ouverte exactement à partir de `π_sq = 4`. -/
theorem gate_iff_sqPi_le {d : ℕ} (hd : 2 ≤ d) : 0 < CM d ↔ sqPerimeter / 2 ≤ (d : ℝ) := by
  rw [gate_iff hd, sqPi_eq_four]
  exact_mod_cast Iff.rfl

/-- La porte est ouverte exactement lorsque l'orbite circulaire n'est plus stable. -/
theorem gate_iff_not_stable {d : ℕ} (hd : 2 ≤ d) {L k r₀ : ℝ} (hk : 0 < k) (hr₀ : 0 < r₀)
    (hcirc : L ^ 2 = k * r₀ ^ (4 - (d : ℤ))) :
    0 < CM d ↔ ¬ deriv (radialForce L k d) r₀ < 0 := by
  rw [stable_iff hk d hr₀ hcirc, gate_iff hd]
  omega

/-- Pour `d ≥ 3`, toutes les orbites circulaires sont stables exactement lorsque la porte est
fermée. -/
theorem allStable_iff_gate_closed {d : ℕ} (hd : 3 ≤ d) :
    AllCircularOrbitsStable d ↔ ¬ 0 < CM d := by
  rw [stable_iff_eq_three hd, gate_iff (by omega)]
  omega

/-- Gołąb, Ehrenfest et la cohérence portent le même `4`, et la porte commande les bits. -/
theorem golab_gate {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) {d : ℕ}
    (hd : 3 ≤ d) (A : ℝ) :
    (0 < CM d ↔ sqPerimeter / 2 ≤ (d : ℝ)) ∧
    (AllCircularOrbitsStable d ↔ ¬ 0 < CM d) ∧
    (1 ≤ bitsAvailable G hbar c d A ↔
      sqPerimeter / 2 ≤ (d : ℝ) ∧ HorizonCost.bitArea G hbar c ≤ A) := by
  refine ⟨gate_iff_sqPi_le (by omega), allStable_iff_gate_closed hd, ?_⟩
  rw [one_le_bitsAvailable_iff hG hhb hc (by omega) A, sqPi_eq_four]
  exact and_congr_left' (by exact_mod_cast Iff.rfl)

end NRS3QuantumInformation.GolabGate
