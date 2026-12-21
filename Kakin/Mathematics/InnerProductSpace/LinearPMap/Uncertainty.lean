/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!

# Commutator uncertainty relations and canonical eigenvector exclusion

Trimmed directly onto pure Mathlib for `Kakin`.

## Key results

- `LinearPMap.IsFormalAdjoint.commutator_uncertainty` :
  `(1 / 2) * ‖⟪ψ, A (B ψ) - B (A ψ)⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖` on `D(AB) ∩ D(BA)`
  for formally self-adjoint `A, B`.
- `LinearPMap.IsFormalAdjoint.canonical_commutator_lower_bound` :
  `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ - a • ψ‖ * ‖Q ψ - b • ψ‖` for all real `a, b`.
- `LinearPMap.IsFormalAdjoint.not_eigenvector_left_and_right_of_canonical_commutator` :
  no nonzero vector in `D(PQ) ∩ D(QP)` with `[P, Q] ψ = I • ψ` is an eigenvector of `P` or `Q`.
-/

@[expose] public section

open Complex InnerProductSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace LinearPMap.IsFormalAdjoint

private lemma two_mul_im_inner_smul_sub_eq_norm_commutator {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    2 * |(⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩, (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im| =
      ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ := by
  set u := (a : ℂ) • ψ - A ⟨ψ, hψA⟩
  set v := (b : ℂ) • ψ - B ⟨ψ, hψB⟩
  have hvA : v ∈ A.domain := A.domain.sub_mem (A.domain.smul_mem _ hψA) hAB
  have huB : u ∈ B.domain := B.domain.sub_mem (B.domain.smul_mem _ hψB) hBA
  have hu : ⟪u, v⟫_ℂ = ⟪ψ, (a : ℂ) • v - A ⟨v, hvA⟩⟫_ℂ := by
    simp only [u, inner_sub_left, inner_smul_left, Complex.conj_ofReal, inner_sub_right,
      inner_smul_right]
    rw [hA ⟨ψ, hψA⟩ ⟨v, hvA⟩]
  have hv : ⟪v, u⟫_ℂ = ⟪ψ, (b : ℂ) • u - B ⟨u, huB⟩⟫_ℂ := by
    simp only [v, inner_sub_left, inner_smul_left, Complex.conj_ofReal, inner_sub_right,
      inner_smul_right]
    rw [hB ⟨ψ, hψB⟩ ⟨u, huB⟩]
  have hAv : A ⟨v, hvA⟩ = (b : ℂ) • A ⟨ψ, hψA⟩ - A ⟨B ⟨ψ, hψB⟩, hAB⟩ := by
    have : (⟨v, hvA⟩ : A.domain) = (b : ℂ) • ⟨ψ, hψA⟩ - ⟨B ⟨ψ, hψB⟩, hAB⟩ := rfl
    rw [this, map_sub, map_smul]
  have hBu : B ⟨u, huB⟩ = (a : ℂ) • B ⟨ψ, hψB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩ := by
    have : (⟨u, huB⟩ : B.domain) = (a : ℂ) • ⟨ψ, hψB⟩ - ⟨A ⟨ψ, hψA⟩, hBA⟩ := rfl
    rw [this, map_sub, map_smul]
  have hcomm : ((a : ℂ) • v - A ⟨v, hvA⟩) - ((b : ℂ) • u - B ⟨u, huB⟩) =
      A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩ := by
    rw [hAv, hBu]
    simp only [u, v]
    module
  have him : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = ((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
    rw [← inner_conj_symm v u, Complex.sub_conj]
  have hdiff : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ =
      ⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ := by
    rw [hu, hv, ← inner_sub_right, hcomm]
  have hnorm : ‖((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I‖ = 2 * |(⟪u, v⟫_ℂ).im| := by
    simp
  rw [← hnorm, ← him, hdiff]

/-- **Commutator uncertainty inequality** (Teschl, Theorem 8.2): for formally self-adjoint
operators `A, B` and `ψ` in the common product domain `D(AB) ∩ D(BA)`,
`(1 / 2) * ‖⟪ψ, [A, B] ψ⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖`. -/
theorem commutator_uncertainty {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    (1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ ≤
      ‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖ := by
  rw [← two_mul_im_inner_smul_sub_eq_norm_commutator hA hB a b hψA hψB hAB hBA,
    norm_sub_rev (A ⟨ψ, hψA⟩), norm_sub_rev (B ⟨ψ, hψB⟩)]
  have hcs := (Complex.abs_im_le_norm ⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩,
    (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).trans (norm_inner_le_norm _ _)
  linarith

/-- **Homogeneous canonical commutator bound**: if `P, Q` are formally self-adjoint with
`P (Q ψ) - Q (P ψ) = I • ψ` on `D(PQ) ∩ D(QP)`, then for all real `a, b`,
`(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ - a • ψ‖ * ‖Q ψ - b • ψ‖`. -/
theorem canonical_commutator_lower_bound {P Q : E →ₗ.[ℂ] E}
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) (a b : ℝ) {ψ : E}
    (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖P ⟨ψ, hψP⟩ - (a : ℂ) • ψ‖ * ‖Q ⟨ψ, hψQ⟩ - (b : ℂ) • ψ‖ := by
  have h := commutator_uncertainty hP hQ a b hψP hψQ hPQ_dom hQP_dom
  simpa [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul] using h

private lemma inner_commutator_eq_zero_of_apply_eq_smul {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) {ψ : E} (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain)
    {lam : ℂ} (hlam : A ⟨ψ, hψA⟩ = lam • ψ) :
    ⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ = 0 := by
  by_cases hψ : ψ = 0
  · subst hψ; simp
  · have hreal : starRingEnd ℂ lam = lam := by
      have h := hA ⟨ψ, hψA⟩ ⟨ψ, hψA⟩
      rw [hlam, inner_smul_left, inner_smul_right] at h
      have hnn : ⟪ψ, ψ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hψ
      exact mul_right_cancel₀ hnn h
    have hBA' : B ⟨A ⟨ψ, hψA⟩, hBA⟩ = lam • B ⟨ψ, hψB⟩ := by
      have : (⟨A ⟨ψ, hψA⟩, hBA⟩ : B.domain) = lam • ⟨ψ, hψB⟩ := Subtype.ext hlam
      rw [this, map_smul]
    rw [inner_sub_right, ← hA ⟨ψ, hψA⟩ ⟨B ⟨ψ, hψB⟩, hAB⟩, hBA', hlam, inner_smul_left, hreal,
      inner_smul_right, sub_self]

/-- **Eigenvector exclusion for canonical pairs**: a nonzero vector `ψ` in `D(PQ) ∩ D(QP)` with
`P (Q ψ) - Q (P ψ) = I • ψ` for formally self-adjoint `P, Q` cannot be an eigenvector of `P` or
of `Q`. -/
theorem not_eigenvector_left_and_right_of_canonical_commutator {P Q : E →ₗ.[ℂ] E}
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) {ψ : E}
    (hψ : ψ ≠ 0) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (¬ ∃ lam : ℂ, P ⟨ψ, hψP⟩ = lam • ψ) ∧ (¬ ∃ lam : ℂ, Q ⟨ψ, hψQ⟩ = lam • ψ) := by
  have h1 : ⟪ψ, P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩⟫_ℂ ≠ 0 := by
    rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    exact mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ)))
  have h2 : ⟪ψ, Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ - P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩⟫_ℂ ≠ 0 := by
    rw [← neg_sub (P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩) (Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩), inner_neg_right,
      neg_ne_zero]
    exact h1
  exact ⟨fun ⟨_, h⟩ =>
      h1 (inner_commutator_eq_zero_of_apply_eq_smul hP hψP hψQ hPQ_dom hQP_dom h),
    fun ⟨_, h⟩ =>
      h2 (inner_commutator_eq_zero_of_apply_eq_smul hQ hψQ hψP hQP_dom hPQ_dom h)⟩

end LinearPMap.IsFormalAdjoint

end ComplexSpace
