/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Kakin.NavaRobertsonIndependent.Mathematics.D8_Szego
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# D9 — Strict monotonicity of `C_N` and `geometricGap`

`CoherenceConstant`, and so `geometricGap`, is strictly increasing for `d ≥ 4`. Hence `d = 4`
is the minimum on `d ≥ 4`, and every value lies strictly below `CoherenceConstantInf`.

No numerical sweep is used. `ring` only certifies polynomial identities in the real `π`; the
sign of the derivative comes from `3 < π < 22/7`, certified Taylor bounds and a Bernstein
certificate that the remainder is negative on the relevant box.

## Main results

- `Gnomon.CoherenceConstant_strictMonoOn_ge_four` : `C_N` is strictly increasing on `d ≥ 4`.
- `Gnomon.CoherenceConstant_lt_CoherenceConstantInf` : `C_N(d) < C_N^∞` for `d ≥ 4`.
- `Gnomon.geometricGap_lt_deltaInf` : `δ(d) < δ_∞` for `d ≥ 4`.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace Gnomon

private lemma sin_taylor_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x :=
  Real.sin_ge_sub_cube hx

private lemma cos_taylor_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, deriv f t = -t + t ^ 3 / 6 + Real.sin t := by
    intro t
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    have hs := sin_taylor_lower ht.le
    nlinarith
  have h := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h
  nlinarith

private lemma sin_taylor_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
    intro t
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    have hc := cos_taylor_upper ht.le
    nlinarith
  have h := hmono (by simp) hx hx
  simp only [f, Real.sin_zero] at h
  nlinarith

private lemma cos_taylor_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t =>
    Real.cos t - 1 + t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720
  have hderiv : ∀ t : ℝ,
      deriv f t = -Real.sin t + t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    have hs := sin_taylor_upper ht.le
    nlinarith
  have h := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h
  nlinarith

/- Elementary polynomial bound for the remainder used below.
The box is `0 ≤ y ≤ 1/5`, `3 ≤ p ≤ 22/7`. Setting `t = p * y ∈ [0, 22/35]` and
`s = t² ∈ [0, 2/5]`, we group by powers of `p²` and bound each univariate cubic
on `[0, 22/35]` directly. -/
private lemma remainder_poly_neg {y p : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 5)
    (hp0 : 3 ≤ p) (hp1 : p ≤ 22 / 7) :
    (5 * p ^ 12 * y ^ 12 - 180 * p ^ 10 * y ^ 10 +
      1880 * p ^ 8 * y ^ 8 - 160 * p ^ 8 * y ^ 6 +
      160 * p ^ 8 * y ^ 5 - 7552 * p ^ 6 * y ^ 6 -
      384 * p ^ 6 * y ^ 5 + 2048 * p ^ 6 * y ^ 4 -
      2144 * p ^ 6 * y ^ 3 + 6720 * p ^ 4 * y ^ 4 +
      7680 * p ^ 4 * y ^ 3 - 5760 * p ^ 4 * y ^ 2 +
      7680 * p ^ 4 * y + 34560 * p ^ 2 * y ^ 2 -
      46080 * p ^ 2 * y - 11520 * p ^ 2 + 69120) / 5760 < 0 := by
  have hp_pos : 0 < p := by linarith
  let t : ℝ := p * y
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 22 / 35 := by
    dsimp [t]
    nlinarith
  let s : ℝ := t ^ 2
  have hs0 : 0 ≤ s := sq_nonneg t
  have hs1 : s ≤ 2 / 5 := by
    dsimp [s]
    nlinarith
  have hrewrite :
      5 * p ^ 12 * y ^ 12 - 180 * p ^ 10 * y ^ 10 +
        1880 * p ^ 8 * y ^ 8 - 160 * p ^ 8 * y ^ 6 +
        160 * p ^ 8 * y ^ 5 - 7552 * p ^ 6 * y ^ 6 -
        384 * p ^ 6 * y ^ 5 + 2048 * p ^ 6 * y ^ 4 -
        2144 * p ^ 6 * y ^ 3 + 6720 * p ^ 4 * y ^ 4 +
        7680 * p ^ 4 * y ^ 3 - 5760 * p ^ 4 * y ^ 2 +
        7680 * p ^ 4 * y + 34560 * p ^ 2 * y ^ 2 -
        46080 * p ^ 2 * y - 11520 * p ^ 2 + 69120 =
      (5 * s ^ 6 - 180 * s ^ 5 + 1880 * s ^ 4 - 8992 * s ^ 3 +
          25152 * s ^ 2 - 17280 * s - 34560) +
        p * (t * (1056 * s ^ 2 - 11616 * s + 23040)) +
        (p ^ 2 - 9) * (-11520 + (-160 * s ^ 3 + 2048 * s ^ 2 - 5760 * s) +
          p * (t * (160 * s ^ 2 - 2144 * s + 7680))) := by
    dsimp [s, t]
    ring
  have hG_part1 :
      5 * s ^ 6 - 180 * s ^ 5 + 1880 * s ^ 4 - 8992 * s ^ 3 +
        25152 * s ^ 2 - 17280 * s - 34560 ≤ -7219 * s - 34560 := by
    have h1 : 5 * s ^ 6 - 180 * s ^ 5 ≤ 0 := by
      have : s ^ 5 * (5 * s - 180) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    have h2 : 1880 * s ^ 4 - 8992 * s ^ 3 ≤ 0 := by
      have : s ^ 3 * (1880 * s - 8992) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    have h3 : 25152 * s ^ 2 ≤ 10061 * s := by
      have : s * (25152 * s - 10061) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
      linarith
    linarith
  have hC_nonneg : 0 ≤ 1056 * s ^ 2 - 11616 * s + 23040 := by
    nlinarith [sq_nonneg s]
  have hC_upper : 1056 * s ^ 2 - 11616 * s + 23040 ≤ 23040 - 11193 * s := by
    have : s * (1056 * s - 423) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    linarith
  have hG_part2 :
      p * (t * (1056 * s ^ 2 - 11616 * s + 23040)) ≤
        (22 / 7 : ℝ) * (t * (23040 - 11193 * s)) := by
    have htC : 0 ≤ t * (1056 * s ^ 2 - 11616 * s + 23040) :=
      mul_nonneg ht0 hC_nonneg
    calc
      p * (t * (1056 * s ^ 2 - 11616 * s + 23040))
          ≤ (22 / 7 : ℝ) * (t * (1056 * s ^ 2 - 11616 * s + 23040)) :=
            mul_le_mul_of_nonneg_right hp1 htC
      _ ≤ (22 / 7 : ℝ) * (t * (23040 - 11193 * s)) := by
            have := mul_le_mul_of_nonneg_left hC_upper ht0
            nlinarith
  have hG_end :
      -7219 * s - 34560 + (22 / 7 : ℝ) * (t * (23040 - 11193 * s)) ≤ -600 := by
    have hdiff : (22 / 35 - t) *
        ((22 / 7 : ℝ) * 11193 * (t ^ 2 + (22 / 35) * t + (22 / 35) ^ 2) +
          7219 * (t + 22 / 35) - (22 / 7 : ℝ) * 23040) ≤ 0 := by
      have hfac :
          (22 / 7 : ℝ) * 11193 * (t ^ 2 + (22 / 35) * t + (22 / 35) ^ 2) +
            7219 * (t + 22 / 35) - (22 / 7 : ℝ) * 23040 ≤ 0 := by
        nlinarith [sq_nonneg t]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac
    dsimp [s]
    nlinarith [hdiff]
  have hB_upper :
      -11520 + (-160 * s ^ 3 + 2048 * s ^ 2 - 5760 * s) +
        p * (t * (160 * s ^ 2 - 2144 * s + 7680)) ≤ 200 := by
    have hf2 : -160 * s ^ 3 + 2048 * s ^ 2 - 5760 * s ≤ -4940 * s := by
      have h1 : -160 * s ^ 3 ≤ 0 := by nlinarith [pow_nonneg hs0 3]
      have h2 : s * (2048 * s - 820) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
      linarith
    have hf3_nn : 0 ≤ 160 * s ^ 2 - 2144 * s + 7680 := by
      nlinarith [sq_nonneg s]
    have hf3_up : 160 * s ^ 2 - 2144 * s + 7680 ≤ 7680 - 2080 * s := by
      have : s * (160 * s - 64) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
      linarith
    have hpt :
        p * (t * (160 * s ^ 2 - 2144 * s + 7680)) ≤
          (22 / 7 : ℝ) * (t * (7680 - 2080 * s)) := by
      have ht3 : 0 ≤ t * (160 * s ^ 2 - 2144 * s + 7680) :=
        mul_nonneg ht0 hf3_nn
      calc
        p * (t * (160 * s ^ 2 - 2144 * s + 7680))
            ≤ (22 / 7 : ℝ) * (t * (160 * s ^ 2 - 2144 * s + 7680)) :=
              mul_le_mul_of_nonneg_right hp1 ht3
        _ ≤ (22 / 7 : ℝ) * (t * (7680 - 2080 * s)) := by
              have := mul_le_mul_of_nonneg_left hf3_up ht0
              nlinarith
    have hB_end :
        -11520 - 4940 * s + (22 / 7 : ℝ) * (t * (7680 - 2080 * s)) ≤ 200 := by
      have hdiff : (22 / 35 - t) *
          ((22 / 7 : ℝ) * 2080 * (t ^ 2 + (22 / 35) * t + (22 / 35) ^ 2) +
            4940 * (t + 22 / 35) - (22 / 7 : ℝ) * 7680) ≤ 0 := by
        have hfac :
            (22 / 7 : ℝ) * 2080 * (t ^ 2 + (22 / 35) * t + (22 / 35) ^ 2) +
              4940 * (t + 22 / 35) - (22 / 7 : ℝ) * 7680 ≤ 0 := by
          nlinarith [sq_nonneg t]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac
      dsimp [s]
      nlinarith [hdiff]
    linarith
  have hp2_0 : 0 ≤ p ^ 2 - 9 := by nlinarith
  have hp2_1 : p ^ 2 - 9 ≤ 1 := by nlinarith
  have hB_term :
      (p ^ 2 - 9) * (-11520 + (-160 * s ^ 3 + 2048 * s ^ 2 - 5760 * s) +
        p * (t * (160 * s ^ 2 - 2144 * s + 7680))) ≤ 200 := by
    calc
      (p ^ 2 - 9) * (-11520 + (-160 * s ^ 3 + 2048 * s ^ 2 - 5760 * s) +
          p * (t * (160 * s ^ 2 - 2144 * s + 7680)))
          ≤ (p ^ 2 - 9) * 200 := mul_le_mul_of_nonneg_left hB_upper hp2_0
      _ ≤ 1 * 200 := mul_le_mul_of_nonneg_right hp2_1 (by norm_num)
      _ = 200 := by norm_num
  have hnum_neg :
      5 * p ^ 12 * y ^ 12 - 180 * p ^ 10 * y ^ 10 +
        1880 * p ^ 8 * y ^ 8 - 160 * p ^ 8 * y ^ 6 +
        160 * p ^ 8 * y ^ 5 - 7552 * p ^ 6 * y ^ 6 -
        384 * p ^ 6 * y ^ 5 + 2048 * p ^ 6 * y ^ 4 -
        2144 * p ^ 6 * y ^ 3 + 6720 * p ^ 4 * y ^ 4 +
        7680 * p ^ 4 * y ^ 3 - 5760 * p ^ 4 * y ^ 2 +
        7680 * p ^ 4 * y + 34560 * p ^ 2 * y ^ 2 -
        46080 * p ^ 2 * y - 11520 * p ^ 2 + 69120 < 0 := by
    linarith [hrewrite, hG_part1, hG_part2, hG_end, hB_term]
  exact div_neg_of_neg_of_pos hnum_neg (by norm_num)

/-- `C_N²` as a function of the angle `x = π/(d+1)`. -/
private noncomputable def coherenceSqAngle (x : ℝ) : ℝ :=
  ((Real.pi ^ 2 / x ^ 2 - 2 * Real.pi / x - 4 + 8 * x / Real.pi) / 3) *
      Real.tan x ^ 2 - 2 + 4 * x / Real.pi

private lemma CoherenceConstantSq_eq_coherenceSqAngle (d : ℕ) (hd : 4 ≤ d) :
    CoherenceConstantSq d = coherenceSqAngle (theta d) := by
  have hN : Nreal d ≠ 0 := by unfold Nreal; positivity
  have htpos : 0 < theta d := by unfold theta Nreal; positivity
  have htlt : theta d < Real.pi / 2 := by
    unfold theta Nreal
    rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < (d:ℝ) + 1) (by norm_num : (0:ℝ) < 2)]
    nlinarith [show (4 : ℝ) ≤ d by exact_mod_cast hd, Real.pi_pos]
  have hcos : Real.cos (theta d) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, htlt⟩).ne'
  have htne : theta d ≠ 0 := htpos.ne'
  have hpiθ : Real.pi = theta d * Nreal d := by
    unfold theta; field_simp
  have hpyth : Real.sin (theta d) ^ 2 = 1 - Real.cos (theta d) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (theta d)
    linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [CoherenceConstantSq, coherenceSqAngle, Real.tan_eq_sin_div_cos, hpiθ]
  unfold Nreal
  field_simp [hcos, htne, hd1]
  rw [hpyth]
  ring

private lemma hasDerivAt_coherenceSqAngle {x : ℝ}
    (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    HasDerivAt coherenceSqAngle
      (((-2 * Real.pi ^ 2 / x ^ 3 + 2 * Real.pi / x ^ 2 + 8 / Real.pi) *
          Real.sin x ^ 2 * Real.cos x +
        2 * (Real.pi ^ 2 / x ^ 2 - 2 * Real.pi / x - 4 +
          8 * x / Real.pi) * Real.sin x +
        12 / Real.pi * Real.cos x ^ 3) /
        (3 * Real.cos x ^ 3)) x := by
  unfold coherenceSqAngle
  have htan : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hcos
  have da := (hasDerivAt_const x (Real.pi ^ 2)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
  have db := (hasDerivAt_const x (2 * Real.pi)).div (hasDerivAt_id x) hx
  have dab := da.sub db
  have dabc := dab.sub (hasDerivAt_const x (4 : ℝ))
  have dd := ((hasDerivAt_const x (8 : ℝ)).mul (hasDerivAt_id x)).div_const Real.pi
  have dQ := dabc.add dd
  have dQdiv3 := dQ.div_const 3
  have dtansq := htan.pow 2
  have dmul := dQdiv3.mul dtansq
  have dsub2 := dmul.sub (hasDerivAt_const x (2 : ℝ))
  have de := ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id x)).div_const Real.pi
  have dfinal := dsub2.add de
  refine dfinal.congr_deriv ?_
  simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply]
  field_simp [hx, Real.pi_ne_zero]
  have hsin : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [hsin]
  ring

private lemma taylor_rem_eq {x p : ℝ} (hx : x ≠ 0) (hp : p ≠ 0) :
    p * ((-2 * p ^ 2 / x ^ 3 + 2 * p / x ^ 2 + 8 / p) *
        ((x - x ^ 3 / 6) ^ 2 * (1 - x ^ 2 / 2)) +
      2 * (p ^ 2 / x ^ 2 - 2 * p / x - 4 + 8 * x / p) *
        (x - x ^ 3 / 6 + x ^ 5 / 120) +
      12 / p * (1 - x ^ 2 / 2 + x ^ 4 / 24) ^ 3) =
    (5 * p ^ 12 * (x / p) ^ 12 - 180 * p ^ 10 * (x / p) ^ 10 +
      1880 * p ^ 8 * (x / p) ^ 8 - 160 * p ^ 8 * (x / p) ^ 6 +
      160 * p ^ 8 * (x / p) ^ 5 - 7552 * p ^ 6 * (x / p) ^ 6 -
      384 * p ^ 6 * (x / p) ^ 5 + 2048 * p ^ 6 * (x / p) ^ 4 -
      2144 * p ^ 6 * (x / p) ^ 3 + 6720 * p ^ 4 * (x / p) ^ 4 +
      7680 * p ^ 4 * (x / p) ^ 3 - 5760 * p ^ 4 * (x / p) ^ 2 +
      7680 * p ^ 4 * (x / p) + 34560 * p ^ 2 * (x / p) ^ 2 -
      46080 * p ^ 2 * (x / p) - 11520 * p ^ 2 + 69120) / 5760 := by
  field_simp [hx, hp]
  ring

private lemma deriv_coherenceSqAngle_neg {x : ℝ}
    (hx0 : 0 < x) (hx5 : x ≤ Real.pi / 5) :
    deriv coherenceSqAngle x < 0 := by
  have hxhalf : x < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hxone : x ≤ 1 := by
    have hpilt : Real.pi < (4 : ℝ) := Real.pi_lt_four
    nlinarith
  have hcospos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hxhalf⟩
  have hspos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by nlinarith [Real.pi_pos])
  let y : ℝ := x / Real.pi
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy5 : y ≤ 1 / 5 := by
    dsimp [y]
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hpi22 : Real.pi ≤ (22 / 7 : ℝ) := by
    nlinarith [Real.pi_lt_d20]
  have hpoly := remainder_poly_neg hy0 hy5 hpi3 hpi22
  let sl : ℝ := x - x ^ 3 / 6
  let su : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120
  let cl : ℝ := 1 - x ^ 2 / 2
  let cu : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24
  let q : ℝ := Real.pi ^ 2 / x ^ 2 - 2 * Real.pi / x - 4 +
    8 * x / Real.pi
  let qp : ℝ := -2 * Real.pi ^ 2 / x ^ 3 + 2 * Real.pi / x ^ 2 +
    8 / Real.pi
  have hsl : sl ≤ Real.sin x := by
    simpa [sl] using sin_taylor_lower hx0.le
  have hsu : Real.sin x ≤ su := by
    simpa [su] using sin_taylor_upper hx0.le
  have hcl : cl ≤ Real.cos x := by
    simpa [cl] using Real.one_sub_sq_div_two_le_cos (x := x)
  have hcu : Real.cos x ≤ cu := by
    simpa [cu] using cos_taylor_upper hx0.le
  have hsl0 : 0 < sl := by
    dsimp [sl]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hxpow : x ^ 3 = x * x ^ 2 := by ring
    rw [hxpow]
    nlinarith
  have hcl0 : 0 < cl := by
    dsimp [cl]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    nlinarith
  have hcu0 : 0 < cu := lt_of_lt_of_le hcospos hcu
  have hqpos : 0 < q := by
    have hypos : 0 < y := by dsimp [y]; positivity
    have hy_sq : y ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hy0 hy5 2
    have hbase : 0 < 1 - 2 * y - 4 * y ^ 2 + 8 * y ^ 3 := by
      have hy3 : 0 ≤ y ^ 3 := by positivity
      nlinarith
    dsimp [q, y] at hbase ⊢
    field_simp [hx0.ne', Real.pi_ne_zero] at hbase ⊢
    nlinarith [sq_nonneg x, sq_nonneg Real.pi]
  have hqpneg : qp < 0 := by
    have hypos : 0 < y := by dsimp [y]; positivity
    have hy3 : y ^ 3 ≤ (1 / 5 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hy0 hy5 3
    have hbase : -2 + 2 * y + 8 * y ^ 3 < 0 := by nlinarith
    dsimp [qp, y] at hbase ⊢
    field_simp [hx0.ne', Real.pi_ne_zero] at hbase ⊢
    nlinarith [sq_nonneg x, sq_nonneg Real.pi]
  have hsq : sl ^ 2 ≤ Real.sin x ^ 2 :=
    pow_le_pow_left₀ hsl0.le hsl 2
  have hprod : sl ^ 2 * cl ≤ Real.sin x ^ 2 * Real.cos x := by
    exact mul_le_mul hsq hcl hcl0.le (sq_nonneg _)
  have hcube : Real.cos x ^ 3 ≤ cu ^ 3 :=
    pow_le_pow_left₀ hcospos.le hcu 3
  have hupper :
      qp * (Real.sin x ^ 2 * Real.cos x) + 2 * q * Real.sin x +
          12 / Real.pi * Real.cos x ^ 3 ≤
        qp * (sl ^ 2 * cl) + 2 * q * su +
          12 / Real.pi * cu ^ 3 := by
    have h1 := mul_le_mul_of_nonpos_left hprod hqpneg.le
    have h2 := mul_le_mul_of_nonneg_left hsu (by positivity : 0 ≤ 2 * q)
    have h3 := mul_le_mul_of_nonneg_left hcube
      (by positivity : 0 ≤ 12 / Real.pi)
    linarith
  have hrem : qp * (sl ^ 2 * cl) + 2 * q * su +
      12 / Real.pi * cu ^ 3 < 0 := by
    have heq :
        Real.pi * (qp * (sl ^ 2 * cl) + 2 * q * su +
          12 / Real.pi * cu ^ 3) =
        (5 * Real.pi ^ 12 * y ^ 12 - 180 * Real.pi ^ 10 * y ^ 10 +
          1880 * Real.pi ^ 8 * y ^ 8 - 160 * Real.pi ^ 8 * y ^ 6 +
          160 * Real.pi ^ 8 * y ^ 5 - 7552 * Real.pi ^ 6 * y ^ 6 -
          384 * Real.pi ^ 6 * y ^ 5 + 2048 * Real.pi ^ 6 * y ^ 4 -
          2144 * Real.pi ^ 6 * y ^ 3 + 6720 * Real.pi ^ 4 * y ^ 4 +
          7680 * Real.pi ^ 4 * y ^ 3 - 5760 * Real.pi ^ 4 * y ^ 2 +
          7680 * Real.pi ^ 4 * y + 34560 * Real.pi ^ 2 * y ^ 2 -
          46080 * Real.pi ^ 2 * y - 11520 * Real.pi ^ 2 + 69120) / 5760 := by
      dsimp [qp, q, sl, su, cl, cu, y]
      exact taylor_rem_eq hx0.ne' Real.pi_ne_zero
    rw [← heq] at hpoly
    by_contra h
    push Not at h
    linarith [mul_nonneg Real.pi_pos.le h]
  have hnum := hupper.trans_lt hrem
  rw [(hasDerivAt_coherenceSqAngle hx0.ne' hcospos.ne').deriv]
  dsimp [qp, q] at hnum ⊢
  apply div_neg_of_neg_of_pos _ (by positivity)
  linarith [hnum]

private lemma coherenceSqAngle_strictAntiOn :
    StrictAntiOn coherenceSqAngle (Set.Ioc 0 (Real.pi / 5)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 5))
  · intro x hx
    obtain ⟨hx0, hx5⟩ := hx
    have hxhalf : x < Real.pi / 2 := by nlinarith [Real.pi_pos, hx5]
    have hcospos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxhalf⟩
    exact (hasDerivAt_coherenceSqAngle hx0.ne' hcospos.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact deriv_coherenceSqAngle_neg hx.1 hx.2.le

/-- `C_N²` is strictly increasing on `d ≥ 4`. -/
theorem CoherenceConstantSq_strictMonoOn_ge_four :
    StrictMonoOn CoherenceConstantSq {d : ℕ | 4 ≤ d} := by
  intro a ha b hb hab
  rw [CoherenceConstantSq_eq_coherenceSqAngle a ha,
    CoherenceConstantSq_eq_coherenceSqAngle b hb]
  have hta0 : 0 < theta a := by unfold theta Nreal; positivity
  have htb0 : 0 < theta b := by unfold theta Nreal; positivity
  have hta5 : theta a ≤ Real.pi / 5 := by
    unfold theta Nreal
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
    have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [Real.pi_pos]
  have htb5 : theta b ≤ Real.pi / 5 := by
    unfold theta Nreal
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
    have hbR : (4 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith [Real.pi_pos]
  have htheta : theta b < theta a := by
    unfold theta Nreal
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have habR : (a : ℝ) < b := by exact_mod_cast hab
    nlinarith [Real.pi_pos]
  exact coherenceSqAngle_strictAntiOn ⟨htb0, htb5⟩ ⟨hta0, hta5⟩ htheta

/-- `C_N` is strictly increasing on `d ≥ 4`. -/
theorem CoherenceConstant_strictMonoOn_ge_four :
    StrictMonoOn CoherenceConstant {d : ℕ | 4 ≤ d} := by
  intro a ha b hb hab
  unfold CoherenceConstant
  exact Real.sqrt_lt_sqrt (zero_le_one.trans (one_lt_CoherenceConstantSq a ha).le)
    (CoherenceConstantSq_strictMonoOn_ge_four ha hb hab)

/-- `δ` is strictly increasing on `d ≥ 4`. -/
theorem geometricGap_strictMonoOn_ge_four :
    StrictMonoOn geometricGap {d : ℕ | 4 ≤ d} := by
  intro a ha b hb hab
  simpa [geometricGap] using CoherenceConstant_strictMonoOn_ge_four ha hb hab

/-- `C_N(4)` is the minimum on `d ≥ 4`. -/
theorem CoherenceConstant_four_le (d : ℕ) (hd : 4 ≤ d) : CoherenceConstant 4 ≤ CoherenceConstant d
    := by
  rcases eq_or_lt_of_le hd with h | h
  · simp [h]
  · have hmem4 : (4 : ℕ) ∈ {d : ℕ | 4 ≤ d} := le_refl 4
    have hmemd : d ∈ {d : ℕ | 4 ≤ d} := hd
    exact (CoherenceConstant_strictMonoOn_ge_four hmem4 hmemd h).le

/-- `δ(4)` is the minimum on `d ≥ 4`. -/
theorem geometricGap_four_le (d : ℕ) (hd : 4 ≤ d) :
    geometricGap 4 ≤ geometricGap d := by
  simpa [geometricGap] using CoherenceConstant_four_le d hd

/-- `δ(4)²` is the minimum of `δ²` on `d ≥ 4`. -/
theorem geometricGap_sq_four_le (d : ℕ) (hd : 4 ≤ d) :
    geometricGap 4 ^ 2 ≤ geometricGap d ^ 2 := by
  have h4 : 0 < geometricGap 4 := by
    simpa [geometricGap] using one_lt_CoherenceConstant_of_four_le 4 (by omega)
  have hd0 : 0 < geometricGap d := by
    simpa [geometricGap] using one_lt_CoherenceConstant_of_four_le d hd
  nlinarith [geometricGap_four_le d hd]

private theorem CoherenceConstant_tail_strictMono :
    StrictMono (fun n : ℕ => CoherenceConstant (n + 4)) := by
  intro a b hab
  have hmemA : a + 4 ∈ {d : ℕ | 4 ≤ d} := Nat.le_add_left 4 a
  have hmemB : b + 4 ∈ {d : ℕ | 4 ≤ d} := Nat.le_add_left 4 b
  have hlt : a + 4 < b + 4 := by omega
  exact CoherenceConstant_strictMonoOn_ge_four hmemA hmemB hlt

private theorem CoherenceConstant_tail_tendsto :
    Tendsto (fun n : ℕ => CoherenceConstant (n + 4)) atTop (𝓝 CoherenceConstantInf) := by
  exact (Filter.tendsto_add_atTop_iff_nat 4).2 szego_limit_CoherenceConstant

/-- `C_N(d) < C_N^∞` for `d ≥ 4`. -/
theorem CoherenceConstant_lt_CoherenceConstantInf (d : ℕ) (hd : 4 ≤ d) : CoherenceConstant d <
    CoherenceConstantInf := by
  let n := d - 4
  have hdn : n + 4 = d := by dsimp [n]; omega
  have hstep : CoherenceConstant (n + 4) < CoherenceConstant ((n + 1) + 4) :=
    CoherenceConstant_tail_strictMono (Nat.lt_succ_self n)
  have hlimit : CoherenceConstant ((n + 1) + 4) ≤ CoherenceConstantInf :=
    CoherenceConstant_tail_strictMono.monotone.ge_of_tendsto CoherenceConstant_tail_tendsto (n + 1)
  rw [← hdn]
  exact hstep.trans_le hlimit

/-- `δ(d) < δ_∞` for `d ≥ 4`. -/
theorem geometricGap_lt_deltaInf (d : ℕ) (hd : 4 ≤ d) :
    geometricGap d < deltaInf := by
  simpa [geometricGap, deltaInf] using CoherenceConstant_lt_CoherenceConstantInf d hd

end Gnomon
