/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!

# Quadratic-form decay under power iteration for a real symmetric matrix

Trimmed directly onto pure Mathlib for `Kakin`.

## Key results

- `SpectralGap.connected_bounds` : `0 ≤ x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}² ≤ λ₁ᵏ (x ⬝ x - c_{i₀}²)`.
- `SpectralGap.connected_le_exp` : `(x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}²) / μ_{i₀}ᵏ ≤ exp (-Δ k) (x ⬝ x)`.
-/

@[expose] public section

open Matrix Finset

namespace SpectralGap

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}

private lemma dotProduct_pow_mulVec_eq (hT : T.IsHermitian) (m : ℕ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((T ^ m) *ᵥ x) =
      ∑ j, hT.eigenvalues j ^ m * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hT.eigenvectorUnitary
  let d : Fin n → ℝ := hT.eigenvalues
  have hU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hspec : T = U * diagonal d * Uᵀ := by
    simpa [U, d, Matrix.star_eq_conjTranspose, Function.comp_def] using hT.spectral_theorem
  have hpow : T ^ m = U * diagonal (fun j => d j ^ m) * Uᵀ := by
    induction m with
    | zero =>
      simp only [pow_zero, diagonal_one, mul_one]
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Unitary.coe_mul_star_self hT.eigenvectorUnitary).symm
    | succ m ih =>
      rw [pow_succ, ih, hspec]
      calc U * diagonal (fun j => d j ^ m) * Uᵀ * (U * diagonal d * Uᵀ)
          = U * (diagonal (fun j => d j ^ m) * (Uᵀ * U) * diagonal d) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun j => d j ^ (m + 1)) * Uᵀ := by
            rw [hU, mul_one, diagonal_mul_diagonal]
            simp only [pow_succ]
  rw [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  have hy : Uᵀ *ᵥ x = fun j => hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j := by
    ext j
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [U, Matrix.IsHermitian.eigenvectorUnitary, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, star_trivial, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Module.Basis.toMatrix_apply]
  rw [hy]
  simp [d, dotProduct, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **The orthogonal remainder lies between `0` and `λ₁ᵏ ‖x_⊥‖²`**: if every eigenvalue other than
the distinguished index `i₀` lies in `[0, λ₁]`, then
`0 ≤ x ⬝ Tᵏ x - μ_{i₀}ᵏ c_{i₀}² ≤ λ₁ᵏ (x ⬝ x - c_{i₀}²)`. -/
theorem connected_bounds (hT : T.IsHermitian) (i0 : Fin n) {l1 : ℝ}
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ∧
      x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤
        l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := by
  constructor
  · rw [dotProduct_pow_mulVec_eq hT k x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      add_sub_cancel_left]
    exact sum_nonneg fun j hj ↦
      mul_nonneg (pow_nonneg (hlow j (Finset.ne_of_mem_erase hj)).1 _) (sq_nonneg _)
  · rw [dotProduct_pow_mulVec_eq hT k x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      add_sub_cancel_left]
    have hpar : x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 =
        ∑ j ∈ univ.erase i0, ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
      have h0 := dotProduct_pow_mulVec_eq hT 0 x
      simp only [pow_zero, one_mul, Matrix.one_mulVec] at h0
      rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      ring
    rw [hpar, Finset.mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have h := hlow j (Finset.ne_of_mem_erase hj)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 k) (sq_nonneg _)

/-- **Exponential decay of the orthogonal remainder under power iteration**: with
`0 < λ₁ < μ_{i₀}` and `Δ = log (μ_{i₀} / λ₁)`, the remainder of `x ⬝ Tᵏ x` after removing the `i₀`
mode, relative to `μ_{i₀}ᵏ`, is at most `exp (-Δ k) (x ⬝ x) = (λ₁ / μ_{i₀})ᵏ (x ⬝ x)`. -/
theorem connected_le_exp (hT : T.IsHermitian) (i0 : Fin n) {l1 : ℝ} (hl1 : 0 < l1)
    (hgap : l1 < hT.eigenvalues i0)
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : Fin n → ℝ) :
    (x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) /
        hT.eigenvalues i0 ^ k ≤
      Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) * (x ⬝ᵥ x) := by
  have hμ : 0 < hT.eigenvalues i0 := hl1.trans hgap
  have h := (connected_bounds hT i0 hlow k x).2
  have hxx : x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤ x ⬝ᵥ x := by
    nlinarith [sq_nonneg ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖]
  have hpow : 0 < hT.eigenvalues i0 ^ k := pow_pos hμ k
  rw [div_le_iff₀ hpow]
  have hexp : Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) =
      (l1 / hT.eigenvalues i0) ^ k := by
    have h' : -(Real.log (hT.eigenvalues i0 / l1) * k) =
        (k : ℝ) * Real.log (l1 / hT.eigenvalues i0) := by
      rw [Real.log_div hl1.ne' hμ.ne', Real.log_div hμ.ne' hl1.ne']
      ring
    rw [h', Real.exp_natCast_mul, Real.exp_log (div_pos hl1 hμ)]
  rw [hexp]
  calc _ ≤ l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := h
    _ ≤ l1 ^ k * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hxx (pow_nonneg hl1.le _)
    _ = (l1 / hT.eigenvalues i0) ^ k * (x ⬝ᵥ x) * hT.eigenvalues i0 ^ k := by
        rw [div_pow]; field_simp

end SpectralGap
