/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Landauer bridge: Quantum Information → horizon bits

Pure-Mathlib version of `SFLR2W-N/TauCeti/InformationTheory/PartitionEntropy/LandauerBitBridge.lean`
(credits preserved in `CREDITS_CADENA.md`). Proves the uniform `N`-bit register entropy
`N * log 2` and the corresponding Landauer erasure heat `kB * T * (N * log 2)` directly over
Mathlib without external `TauCeti` imports.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace Kakin.PuenteACDM

/-- Shannon entropy (in nats) of a finite discrete probability weight `p : α → ℝ`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ x : α, p x * log (p x)

/-- Uniform weight `1 / 2^N` on an `N`-bit register `Fin N → Bool`. -/
noncomputable def uniformBits (N : ℕ) : (Fin N → Bool) → ℝ :=
  fun _ => (2 ^ N : ℝ)⁻¹

/-- The uniform law on an `N`-bit register `Fin N → Bool` has Shannon entropy `N * log 2`. -/
theorem entropy_uniformOn_bits (N : ℕ) :
    shannonEntropy (uniformBits N) = (N : ℝ) * log 2 := by
  unfold shannonEntropy uniformBits
  have hcard : Fintype.card (Fin N → Bool) = 2 ^ N := by simp
  have hpos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [log_inv]
  field_simp [hpos.ne']
  rw [log_pow]

/-- Minimum Landauer erasure heat for an entropy drop `H` at temperature `T` with
Boltzmann constant `kB`. -/
noncomputable def landauerHeat (kB T H : ℝ) : ℝ :=
  kB * T * H

/-- Landauer erasure cost of a uniform `N`-bit register (`Fin N → Bool`) equals
`kB * T * (N * log 2)`. -/
theorem landauerHeat_uniformOn_bits (kB T : ℝ) (N : ℕ) :
    landauerHeat kB T (shannonEntropy (uniformBits N)) =
      kB * T * ((N : ℝ) * log 2) := by
  rw [entropy_uniformOn_bits]
  rfl

end Kakin.PuenteACDM
