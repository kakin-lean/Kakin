/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández
-/
module

public import Kakin.Mathematics.Combinatorics.SimpleGraph.AdjMatrix.ColoringSign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith

/-!
# A gap for `a • S - b • A` on a properly two-coloured finite graph

Ported from Tau Ceti PR #61848 (Roadmap #7279, `BipartiteSpectralInequalities`)
to pure Mathlib.

Let `S = SimpleGraph.coloringSign ℝ c` be the sign matrix of a proper two-colouring `c` of a
finite graph `G` and `A = G.adjMatrix ℝ`. Since `S * S = 1` and `S * A = -(A * S)`, the square of
`a • S - b • A` is `a ^ 2 • 1 + b ^ 2 • (A * A)`, so every eigenvalue `E` of `a • S - b • A`
satisfies `|a| ≤ |E|`.

## Main results

* `SimpleGraph.coloringSign_sub_adjMatrix_mul_self`:
  `(a • S - b • A) * (a • S - b • A) = a ^ 2 • 1 + b ^ 2 • (A * A)`.
* `SimpleGraph.abs_le_abs_of_coloringSign_sub_adjMatrix_mulVec`: `|a| ≤ |E|` for every eigenvalue
  `E` of `a • S - b • A`.
-/

@[expose] public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The square of `a • S - b • A` for the sign matrix `S` of a proper two-colouring. -/
theorem coloringSign_sub_adjMatrix_mul_self {R : Type*} [CommRing R] (c : G.Coloring Bool)
    (a b : R) :
    (a • coloringSign R c - b • G.adjMatrix R) * (a • coloringSign R c - b • G.adjMatrix R) =
      a ^ 2 • (1 : Matrix V V R) + b ^ 2 • (G.adjMatrix R * G.adjMatrix R) := by
  have hanti : (a • coloringSign R c) * (-(b • G.adjMatrix R)) +
      (-(b • G.adjMatrix R)) * (a • coloringSign R c) = 0 := by
    rw [mul_neg, neg_mul, smul_mul_smul_comm, smul_mul_smul_comm, coloringSign_mul_adjMatrix,
      mul_comm b a]
    simp
  have hsq : (a • coloringSign R c + -(b • G.adjMatrix R)) *
      (a • coloringSign R c + -(b • G.adjMatrix R)) =
      (a • coloringSign R c) * (a • coloringSign R c) +
      (-(b • G.adjMatrix R)) * (-(b • G.adjMatrix R)) := by
    rw [add_mul, mul_add, mul_add]
    simp only [add_assoc]
    congr 1
    rw [← add_assoc, hanti, zero_add]
  rw [sub_eq_add_neg, hsq]
  simp [sq, smul_smul]

/-- **Gap.** Every eigenvalue `E` of `a • S - b • A` satisfies `|a| ≤ |E|`. -/
theorem abs_le_abs_of_coloringSign_sub_adjMatrix_mulVec (c : G.Coloring Bool) {a b E : ℝ}
    {v : V → ℝ} (hv : v ≠ 0)
    (hE : (a • coloringSign ℝ c - b • G.adjMatrix ℝ) *ᵥ v = E • v) : |a| ≤ |E| := by
  have h : ((a • coloringSign ℝ c - b • G.adjMatrix ℝ) *
      (a • coloringSign ℝ c - b • G.adjMatrix ℝ)) *ᵥ v = (E ^ 2) • v := by
    rw [← mulVec_mulVec, hE, mulVec_smul, hE, smul_smul, sq]
  rw [coloringSign_sub_adjMatrix_mul_self] at h
  have h' := congrArg (v ⬝ᵥ ·) h
  simp only [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at h'
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) fun heq => by
      apply hv
      funext i
      have h0 : ∑ j : V, v j * v j = 0 := heq.symm
      have hi : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h0 i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
  have hsymm : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ v)) =
      (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_adjMatrix (α := ℝ)).eq]
  have hAA : 0 ≤ (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hsymm] at h'
  rw [← sq_le_sq]
  nlinarith [sq_nonneg b]

end SimpleGraph
