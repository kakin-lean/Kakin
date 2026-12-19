/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Kakin.CondensedMatter.TightBindingChain.Cube.Basic
public import Kakin.CondensedMatter.TightBindingChain.MaxCurrentState.LongChainMonotonicity
public import Kakin.ProbabilisticTheory.CStarAlgebra.Uncertainty
/-!

# The band of the cube for every size

## i. Overview

In the maximal current state of the cube, `det Σ = (C(x) C(y) C(z))² |det Ω|`. Each axis with
`4` or more sites has `1 < C < C_∞ = √(π² / 3 - 2)`, whatever its length. So the ratio
`det Σ / |det Ω|` of the two sides of Robertson's relation lies strictly between `1` and
`C_∞⁶ = (π² / 3 - 2)³` for every cube with at least `4` sites on each axis. The bound does not
depend on the sizes of the axes.

## ii. Key results

- `uncertaintyRatio_cube_lt` : `C(x) C(y) C(z) < C_∞³` from `4 × 4 × 4` on.
- `det_covarianceMatrix_maxCurrentCubeState_lt` : `det Σ < (π² / 3 - 2)³ |det Ω|` from
  `4 × 4 × 4` on.

## iii. Table of contents

- A. The product of the three constants
- B. The determinant of the covariance matrix

## iv. References

-/

@[expose] public section

namespace CondensedMatter
namespace TightBindingChain
open scoped ComplexOrder selfAdjoint QuantumMechanics.FiniteHilbertSpace
open PhyslibAlpha.ProbabilisticTheory
open QuantumMechanics FiniteHilbertSpace UnitalPositiveLinearMap
open Matrix
variable (Tx Ty Tz : TightBindingChain)

/-! ## A. The product of the three constants -/

/-- The three constants of a cube with at least `4` sites on each axis multiply to less than
`C_∞³`. -/
lemma uncertaintyRatio_cube_lt (hx : Tx.t ≠ 0) (hy : Ty.t ≠ 0) (hz : Tz.t ≠ 0)
    (hNx : 4 ≤ Tx.N) (hNy : 4 ≤ Ty.N) (hNz : 4 ≤ Tz.N) :
    Tx.uncertaintyRatio * Ty.uncertaintyRatio * Tz.uncertaintyRatio <
      √(Real.pi ^ 2 / 3 - 2) ^ 3 := by
  have h0 : ∀ T : TightBindingChain, T.t ≠ 0 → 4 ≤ T.N → 0 < T.uncertaintyRatio :=
    fun T ht hN => zero_lt_one.trans (T.one_lt_uncertaintyRatio ht hN)
  have := mul_lt_mul'' (mul_lt_mul'' (Tx.uncertaintyRatio_lt_sqrt_pi_sq_div_three_sub_two hx hNx)
    (Ty.uncertaintyRatio_lt_sqrt_pi_sq_div_three_sub_two hy hNy) (h0 Tx hx hNx).le
    (h0 Ty hy hNy).le) (Tz.uncertaintyRatio_lt_sqrt_pi_sq_div_three_sub_two hz hNz)
    (mul_pos (h0 Tx hx hNx) (h0 Ty hy hNy)).le (h0 Tz hz hNz).le
  simpa [pow_succ, mul_assoc] using this

/-! ## B. The determinant of the covariance matrix -/

/-- **The cube stays below `C_∞⁶` for every size.** From `4 × 4 × 4` on,
`det Σ < (π² / 3 - 2)³ |det Ω|` in the maximal current state of the cube. -/
lemma det_covarianceMatrix_maxCurrentCubeState_lt (hx : Tx.t ≠ 0) (hy : Ty.t ≠ 0)
    (hz : Tz.t ≠ 0) (hNx : 4 ≤ Tx.N) (hNy : 4 ≤ Ty.N) (hNz : 4 ≤ Tz.N) :
    (covarianceMatrix (Tx.maxCurrentCubeVectorState Ty Tz) (Tx.cubePairs Ty Tz)).det <
      (Real.pi ^ 2 / 3 - 2) ^ 3 *
        |(bracketMatrix (Tx.maxCurrentCubeVectorState Ty Tz) (Tx.cubePairs Ty Tz)).det| := by
  rw [Tx.det_covarianceMatrix_maxCurrentCubeState Ty Tz hx hy hz (by omega) (by omega)
    (by omega), bracketMatrix_cubePairs, det_blockDiagonal, Fin.prod_univ_three]
  simp only [det_fin_two_of, zero_mul, zero_sub, mul_neg, neg_neg]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _))]
  have hpos : 0 < (Tx.axisBracket Ty Tz (Tx.maxCurrentCubeVectorState Ty Tz) 0 *
      Tx.axisBracket Ty Tz (Tx.maxCurrentCubeVectorState Ty Tz) 1 *
      Tx.axisBracket Ty Tz (Tx.maxCurrentCubeVectorState Ty Tz) 2) ^ 2 := by
    rw [sq_axisBracket_maxCurrentCubeState]
    exact (sq_nonneg _).lt_of_ne (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
      (Tx.bound_ne_zero hx (by omega)) (Ty.bound_ne_zero hy (by omega)))
      (Tz.bound_ne_zero hz (by omega)))).symm
  have hC := uncertaintyRatio_cube_lt Tx Ty Tz hx hy hz hNx hNy hNz
  have hπ : 0 < Real.pi ^ 2 / 3 - 2 :=
    Real.sqrt_pos.mp (zero_lt_one.trans one_lt_sqrt_pi_sq_div_three_sub_two)
  have hCsq : (Tx.uncertaintyRatio * Ty.uncertaintyRatio * Tz.uncertaintyRatio) ^ 2 <
      (Real.pi ^ 2 / 3 - 2) ^ 3 := by
    have h1 : 0 ≤ Tx.uncertaintyRatio * Ty.uncertaintyRatio * Tz.uncertaintyRatio :=
      mul_nonneg (mul_nonneg (zero_le_one.trans (Tx.one_le_uncertaintyRatio hx (by omega)))
        (zero_le_one.trans (Ty.one_le_uncertaintyRatio hy (by omega))))
        (zero_le_one.trans (Tz.one_le_uncertaintyRatio hz (by omega)))
    calc _ < (√(Real.pi ^ 2 / 3 - 2) ^ 3) ^ 2 := pow_lt_pow_left₀ hC h1 two_ne_zero
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hπ.le]
  nlinarith [mul_lt_mul_of_pos_right hCsq hpos]

end TightBindingChain
end CondensedMatter
