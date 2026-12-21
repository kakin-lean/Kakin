/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Planck-scale soft coupling and dark-ring transfer matrix

Defines the dimensionless soft-coupling attenuation `softCoupling κ = 1 / (1 + κ)`,
the open-chain lattice speed limit `maxCurrent`, effective band mass `effMass`,
gravitational coupling `gravitationalCoupling`, and the positive semidefinite
rank-one matrix `darkRingTransfer κ v = softCoupling κ • Matrix.vecMulVec v v`.

## Main results

* `TauCeti.PuenteACDM.softCoupling`, `softCoupling_bounds`, `softCoupling_bounds_pos`,
  `softCoupling_strictAntiOn`, `softCoupling_lt_of_coupling_drop`.
* `TauCeti.PuenteACDM.maxCurrent`, `effMass`, `gravitationalCoupling`,
  `gravitationalCoupling_ratio_sq`, `maxCurrent_pos`, `gravitationalCoupling_pos`,
  `softCoupling_gravitationalCoupling_mem_Ioo`.
* `TauCeti.PuenteACDM.darkRingTransfer`, `posSemidef_darkRingTransfer`,
  `darkRingTransfer_mulVec`.
-/

public section

open Real Matrix

namespace TauCeti.PuenteACDM

/-! ## Soft-coupling attenuation -/

/-- Soft-coupling attenuation factor `1 / (1 + κ)` for dimensionless coupling `κ ≥ 0`. -/
noncomputable def softCoupling (κ : ℝ) : ℝ := 1 / (1 + κ)

/-- For `0 ≤ κ`, `0 < softCoupling κ ≤ 1`. -/
lemma softCoupling_bounds {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < softCoupling κ ∧ softCoupling κ ≤ 1 := by
  unfold softCoupling
  have hden : 0 < 1 + κ := by linarith
  refine ⟨by positivity, ?_⟩
  exact (div_le_one hden).2 (by linarith)

/-- For `0 < κ`, `softCoupling κ ∈ (0, 1)`. -/
lemma softCoupling_bounds_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < softCoupling κ ∧ softCoupling κ < 1 := by
  unfold softCoupling
  have hden : 0 < 1 + κ := by linarith
  refine ⟨by positivity, ?_⟩
  exact (div_lt_one hden).2 (by linarith)

/-- `softCoupling` is strictly decreasing on `[0, ∞)`. -/
lemma softCoupling_strictAntiOn : StrictAntiOn softCoupling (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold softCoupling
  have hx1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
  have hy1 : 0 < 1 + y := by linarith [Set.mem_Ici.mp hy]
  rw [div_lt_div_iff₀ hy1 hx1]
  linarith

/-! ## Planck-scale gravitational coupling -/

/-- Maximal group velocity of the open chain. -/
noncomputable def maxCurrent (t a : ℝ) (N : ℕ) : ℝ :=
  2 * |a * t| * Real.cos (Real.pi / ((N : ℝ) + 1))

/-- Effective mass `m* = 1 / (2 t a²)` of the tight-binding band at `k = 0` (`ħ = 1`). -/
noncomputable def effMass (t a : ℝ) : ℝ := 1 / (2 * t * a ^ 2)

/-- Dimensionless gravitational coupling `α_G = G m*² / maxCurrent` (`ħ = 1`),
i.e. `(m* / m_P)²`. -/
noncomputable def gravitationalCoupling (G t a : ℝ) (N : ℕ) : ℝ :=
  G * effMass t a ^ 2 / maxCurrent t a N

/-- Identification `G * m*² / (G * m_P²) = (m* / m_P)²` (dimensionless invariant). -/
lemma gravitationalCoupling_ratio_sq {G mStar mP : ℝ} (hG : G ≠ 0) (hmP : mP ≠ 0) :
    G * mStar ^ 2 / (G * mP ^ 2) = (mStar / mP) ^ 2 := by
  field_simp [hG, hmP]

/-- Strict positivity of `maxCurrent t a N` for `0 < t`, `a ≠ 0`, and `2 ≤ N`. -/
lemma maxCurrent_pos {t a : ℝ} {N : ℕ} (ht : 0 < t) (ha : a ≠ 0) (hN : 2 ≤ N) :
    0 < maxCurrent t a N := by
  unfold maxCurrent
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hgt : (2 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 < N + 1)
  have hangle_pos : 0 < Real.pi / ((N : ℝ) + 1) := div_pos Real.pi_pos hNpos
  have hangle_lt : Real.pi / ((N : ℝ) + 1) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) hgt
  have hcos : 0 < Real.cos (Real.pi / ((N : ℝ) + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hangle_lt⟩
  have _ : 0 < |a * t| := abs_pos.2 (mul_ne_zero ha ht.ne')
  positivity

/-- `gravitationalCoupling G t a N > 0` for `0 < G`, `0 < t`, `a ≠ 0`, `2 ≤ N`. -/
lemma gravitationalCoupling_pos {G t a : ℝ} {N : ℕ}
    (hG : 0 < G) (ht : 0 < t) (ha : a ≠ 0) (hN : 2 ≤ N) :
    0 < gravitationalCoupling G t a N := by
  unfold gravitationalCoupling effMass
  have hJ : 0 < maxCurrent t a N := maxCurrent_pos ht ha hN
  have _ : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  positivity

/-- The soft-coupled Planck-scale gravitational coupling lies strictly in `(0, 1)`. -/
lemma softCoupling_gravitationalCoupling_mem_Ioo {G t a : ℝ} {N : ℕ}
    (hG : 0 < G) (ht : 0 < t) (ha : a ≠ 0) (hN : 2 ≤ N) :
    softCoupling (gravitationalCoupling G t a N) ∈ Set.Ioo 0 1 := by
  exact softCoupling_bounds_pos (gravitationalCoupling_pos hG ht ha hN)

/-! ## Dark-ring rank-one transfer matrix -/

/-- Dark-ring transfer matrix `softCoupling κ • vecMulVec v v` on an index type `ι`. -/
noncomputable def darkRingTransfer {ι : Type*} (κ : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  softCoupling κ • Matrix.vecMulVec v v

/-- `darkRingTransfer κ v` is positive semidefinite for `0 ≤ κ`. -/
lemma posSemidef_darkRingTransfer {ι : Type*} {κ : ℝ} (hκ : 0 ≤ κ) (v : ι → ℝ) :
    (darkRingTransfer κ v).PosSemidef := by
  have hpos : 0 ≤ softCoupling κ := (softCoupling_bounds hκ).1.le
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul hpos

/-- Decreasing the bare coupling `κ` (e.g. after losing mass at the horizon boundary)
strictly relaxes the attenuation factor `1 / (1 + κ)` toward the free limit `1`. -/
lemma softCoupling_lt_of_coupling_drop {κ κ' : ℝ} (hκ' : 0 ≤ κ') (hlt : κ' < κ) :
    softCoupling κ < softCoupling κ' ∧ softCoupling κ' ≤ 1 := by
  refine ⟨softCoupling_strictAntiOn (Set.mem_Ici.mpr hκ')
    (Set.mem_Ici.mpr (le_trans hκ' hlt.le)) hlt,
    (softCoupling_bounds hκ').2⟩

/-- Rank-one action of `darkRingTransfer κ v` on any vector `w`: it retains and attenuates
only the projection along the boundary mode `v` by `softCoupling κ = 1 / (1 + κ)`. -/
lemma darkRingTransfer_mulVec {ι : Type*} [Fintype ι] (κ : ℝ) (v w : ι → ℝ) :
    darkRingTransfer κ v *ᵥ w = (softCoupling κ * (v ⬝ᵥ w)) • v := by
  ext i
  simp [darkRingTransfer, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_left_comm,
    mul_comm, mul_assoc]

end TauCeti.PuenteACDM
