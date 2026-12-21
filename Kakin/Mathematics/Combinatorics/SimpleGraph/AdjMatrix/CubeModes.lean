/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# 3D Kronecker-sum cube modes

Defines the three axis operators on `(V × W) × U`, proves pairwise commutativity
`[axisX A, axisY B] = [axisX A, axisZ C] = [axisY B, axisZ C] = 0`, and establishes the
additive eigenvalue formula `lamA + lamB + lamC` on product modes `v ⊗ w ⊗ u`.

## Main results

* `TauCeti.Matrix.axisX`, `axisY`, `axisZ`: axis operators on `(V × W) × U`.
* `TauCeti.Matrix.cubeHamiltonian`: 3D Kronecker-sum operator.
* `TauCeti.Matrix.commute_axisX_axisY`, `commute_axisX_axisZ`, `commute_axisY_axisZ`.
* `TauCeti.Matrix.cubeMode`: product mode `(v ⊗ w) ⊗ u`.
* `TauCeti.Matrix.cubeHamiltonian_mulVec_cubeMode`: additive eigenvalue formula.

## References

* `Mathlib.LinearAlgebra.Matrix.Kronecker` (`Matrix.mul_kronecker_mul`, `Matrix.one_mulVec`).
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace TauCeti.Matrix

variable {V W U R : Type*}

/-! ## Axis operators and commutativity -/

/-- X-axis operator `A ⊗ I ⊗ I` on `(V × W) × U`. -/
def axisX [DecidableEq W] [DecidableEq U] [Zero R] [One R] [Mul R] (A : Matrix V V R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  (A ⊗ₖ (1 : Matrix W W R)) ⊗ₖ (1 : Matrix U U R)

/-- Y-axis operator `I ⊗ B ⊗ I` on `(V × W) × U`. -/
def axisY [DecidableEq V] [DecidableEq U] [Zero R] [One R] [Mul R] (B : Matrix W W R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  ((1 : Matrix V V R) ⊗ₖ B) ⊗ₖ (1 : Matrix U U R)

/-- Z-axis operator `I ⊗ I ⊗ C` on `(V × W) × U`. -/
def axisZ [DecidableEq V] [DecidableEq W] [Zero R] [One R] [Mul R] (C : Matrix U U R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  (1 : Matrix (V × W) (V × W) R) ⊗ₖ C

/-- 3D Kronecker-sum Hamiltonian `axisX A + axisY B + axisZ C`. -/
def cubeHamiltonian [DecidableEq V] [DecidableEq W] [DecidableEq U]
    [Zero R] [One R] [Mul R] [Add R]
    (A : Matrix V V R) (B : Matrix W W R) (C : Matrix U U R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  axisX (W := W) (U := U) A + axisY (V := V) (U := U) B + axisZ (V := V) (W := W) C

/-- Distinct axes commute: `axisX A` and `axisY B` commute. -/
lemma commute_axisX_axisY [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (A : Matrix V V R) (B : Matrix W W R) :
    Commute (axisX (W := W) (U := U) A) (axisY (V := V) (U := U) B) := by
  simp only [axisX, axisY, Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

/-- Distinct axes commute: `axisX A` and `axisZ C` commute. -/
lemma commute_axisX_axisZ [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (A : Matrix V V R) (C : Matrix U U R) :
    Commute (axisX (W := W) (U := U) A) (axisZ (V := V) (W := W) C) := by
  simp only [axisX, axisZ, Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

/-- Distinct axes commute: `axisY B` and `axisZ C` commute. -/
lemma commute_axisY_axisZ [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (B : Matrix W W R) (C : Matrix U U R) :
    Commute (axisY (V := V) (U := U) B) (axisZ (V := V) (W := W) C) := by
  simp only [axisY, axisZ, Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

/-! ## Product modes and additive eigenvalues -/

/-- Pure tensor product vector `(v ⊗ w) ⊗ u` on `(V × W) × U`. -/
def cubeMode [Mul R] (v : V → R) (w : W → R) (u : U → R) : (V × W) × U → R :=
  fun p ↦ (v p.1.1 * w p.1.2) * u p.2

/-- Product-vector action of a Kronecker product `(M ⊗ N) *ᵥ (a ⊗ b) = (M *ᵥ a) ⊗ (N *ᵥ b)`. -/
private lemma kronecker_mulVec_prod {α β : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (M : Matrix α α R) (N : Matrix β β R) (a : α → R) (b : β → R) (p : α × β) :
    ((M ⊗ₖ N) *ᵥ fun q : α × β ↦ a q.1 * b q.2) p = (M *ᵥ a) p.1 * (N *ᵥ b) p.2 := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  calc
    ∑ i : α, ∑ j : β, (M p.1 i * N p.2 j) * (a i * b j)
        = ∑ i : α, ∑ j : β, (M p.1 i * a i) * (N p.2 j * b j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : α, (M p.1 i * a i) * ∑ j : β, N p.2 j * b j := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ i : α, M p.1 i * a i) * ∑ j : β, N p.2 j * b j := (Finset.sum_mul ..).symm

/-- Additive eigenvalue formula for the 3D Kronecker-sum Hamiltonian on product modes:
`(A ⊗ I ⊗ I + I ⊗ B ⊗ I + I ⊗ I ⊗ C) (v ⊗ w ⊗ u) = (λA + λB + λC) (v ⊗ w ⊗ u)`. -/
lemma cubeHamiltonian_mulVec_cubeMode
    [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (A : Matrix V V R) (B : Matrix W W R) (C : Matrix U U R)
    (v : V → R) (w : W → R) (u : U → R) (lamA lamB lamC : R)
    (hA : A *ᵥ v = lamA • v) (hB : B *ᵥ w = lamB • w) (hC : C *ᵥ u = lamC • u) :
    cubeHamiltonian A B C *ᵥ cubeMode v w u = (lamA + lamB + lamC) • cubeMode v w u := by
  funext p
  simp only [cubeHamiltonian, add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx : (axisX (W := W) (U := U) A *ᵥ cubeMode v w u) p = lamA * cubeMode v w u p := by
    unfold axisX cubeMode
    rw [kronecker_mulVec_prod (a := fun q : V × W ↦ v q.1 * w q.2) (b := u),
      kronecker_mulVec_prod (a := v) (b := w), hA, one_mulVec, one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : (axisY (V := V) (U := U) B *ᵥ cubeMode v w u) p = lamB * cubeMode v w u p := by
    unfold axisY cubeMode
    rw [kronecker_mulVec_prod (a := fun q : V × W ↦ v q.1 * w q.2) (b := u),
      kronecker_mulVec_prod (a := v) (b := w), hB, one_mulVec, one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hz : (axisZ (V := V) (W := W) C *ᵥ cubeMode v w u) p = lamC * cubeMode v w u p := by
    unfold axisZ cubeMode
    rw [kronecker_mulVec_prod (a := fun q : V × W ↦ v q.1 * w q.2) (b := u), one_mulVec, hC]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx, hy, hz]
  ring

end TauCeti.Matrix
