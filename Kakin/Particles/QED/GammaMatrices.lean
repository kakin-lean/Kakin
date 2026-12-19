/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Kakin.Physlib.Relativity.PauliMatrices.Basic

/-!
# Properties of the Dirac γ matrices (self-contained)

Self-contained port of the Clifford algebra and hermiticity properties of the Dirac
γ matrices in the chiral representation, trimmed directly onto Mathlib and
`Kakin.Physlib.Relativity.PauliMatrices.Basic`.

Adapted from `PhyslibAlpha.Particles.QED.GammaMatrices` (original authors: Jinzheng Li,
Nathaneal Sajan, Joseph Tooby-Smith; Apache 2.0).

## Key results

- `Kakin.QED.gammaMatrix_mul_add_swap` : **the Clifford algebra relation**
  `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} 1`.
- `Kakin.QED.gammaMatrix_sq` : `(γ^μ)² = η^{μμ} 1` (no sum).
- `Kakin.QED.gammaMatrix_anticommute` : distinct γ matrices anticommute.
-/

@[expose] public section

namespace Kakin.QED

open Matrix
open scoped PauliMatrix

/-- The Minkowski metric `η = diag(+1, -1, -1, -1)` on `Fin 1 ⊕ Fin 3`. -/
def minkowskiEta : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.diagonal fun
    | Sum.inl _ => 1
    | Sum.inr _ => -1

/-- The Dirac γ matrices in the chiral representation. -/
noncomputable def gammaMatrix (μ : Fin 1 ⊕ Fin 3) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (σ μ) (minkowskiEta μ μ • σ μ) 0

private lemma minkowskiEta_off_diag {μ ν : Fin 1 ⊕ Fin 3} (h : μ ≠ ν) :
    minkowskiEta μ ν = 0 := by
  simp [minkowskiEta, Matrix.diagonal_apply_ne _ h]

lemma pauliMatrix_mul_smul_add_swap (μ ν : Fin 1 ⊕ Fin 3) :
    σ μ * (minkowskiEta ν ν • σ ν) + σ ν * (minkowskiEta μ μ • σ μ) =
      (2 * minkowskiEta μ ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiEta, PauliMatrix.pauliMatrix_mul_self, two_smul,
      PauliMatrix.pauliMatrix_inl_zero_eq_one]

lemma smul_pauliMatrix_mul_add_swap (μ ν : Fin 1 ⊕ Fin 3) :
    (minkowskiEta μ μ • σ μ) * σ ν + (minkowskiEta ν ν • σ ν) * σ μ =
      (2 * minkowskiEta μ ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiEta, PauliMatrix.pauliMatrix_mul_self, two_smul,
      PauliMatrix.pauliMatrix_inl_zero_eq_one]

/-- **The Clifford algebra relation** of the Dirac γ matrices:
`γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} 1`. -/
lemma gammaMatrix_mul_add_swap (μ ν : Fin 1 ⊕ Fin 3) :
    gammaMatrix μ * gammaMatrix ν + gammaMatrix ν * gammaMatrix μ =
      (2 * minkowskiEta μ ν) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [gammaMatrix, gammaMatrix, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    show ((2 * minkowskiEta μ ν) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) =
      Matrix.fromBlocks ((2 * minkowskiEta μ ν) • 1) 0 0 ((2 * minkowskiEta μ ν) • 1) by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]]
  congr 1
  · simpa using pauliMatrix_mul_smul_add_swap μ ν
  · simp
  · simp
  · simpa using smul_pauliMatrix_mul_add_swap μ ν

/-- The square of a γ matrix: `(γ^μ)² = η^{μμ} 1` (no sum). -/
lemma gammaMatrix_sq (μ : Fin 1 ⊕ Fin 3) :
    gammaMatrix μ * gammaMatrix μ =
      (minkowskiEta μ μ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [gammaMatrix, Matrix.fromBlocks_multiply,
    show ((minkowskiEta μ μ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) =
      Matrix.fromBlocks ((minkowskiEta μ μ) • 1) 0 0 ((minkowskiEta μ μ) • 1) by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]]
  congr 1 <;> simp [PauliMatrix.pauliMatrix_mul_self]

/-- The γ matrices of distinct indices anticommute. -/
lemma gammaMatrix_anticommute {μ ν : Fin 1 ⊕ Fin 3} (h : μ ≠ ν) :
    gammaMatrix μ * gammaMatrix ν = -(gammaMatrix ν * gammaMatrix μ) := by
  have hc := gammaMatrix_mul_add_swap μ ν
  rw [minkowskiEta_off_diag h] at hc
  simp only [mul_zero, zero_smul] at hc
  exact eq_neg_of_add_eq_zero_left hc

end Kakin.QED
