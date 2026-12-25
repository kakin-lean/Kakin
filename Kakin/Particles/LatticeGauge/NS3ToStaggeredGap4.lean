/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Kakin.Mathematics.Matrix.DiracChain
public import Kakin.NRS3Independent.D21_ElementalNRSInequality
public import Kakin.NRS3Independent.D8_Szego
public import Kakin.Particles.LatticeGauge.DiracSpeed
public import Kakin.ProbabilisticTheory.Statistics.CramerRao
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# De `d = 3` saturado al gap escalonado en `d = 4`

El ángulo de la cadena es `θ_d = π/(d + 1)`.

En `d = 3` ese ángulo es `π/4`, su coseno es `√2 / 2` y `massSq 3 = 0`.
La coherencia vale `1`. Con masa cero el techo de Dirac es `1`.

En `d = 4` el ángulo es `π/5`. Su coseno es `φ / 2`, y ese mismo coseno es
el nodo de Yukawa: el acople del puente en el primer sitio, solo en la
diagonal. Ahí `massSq 4 = (94 − 42√5) / 5 > 0`.

`φ` y su conjugado son las dos patas de la unidad: `φ + ψ = 1` y
`ψ = −φ⁻¹`. La rapidez de esa unidad es `sinh(log φ) = 1 / 2`, y con esa
masa el techo de Dirac es `φ⁻¹`.

El álgebra escalonada aísla la masa al cuadrado. Si `S² = 1` y `{H, S} = 0`,
entonces `(H + m • S)² = H² + m² • 1`: el cruce se anula. El par quiral
manda el autovalor `μ` a `−μ`.

No hay otro gap medible fuera del gap dimensional. Dimensionar es medir.
En cualquier espacio de Hilbert, para un par de observables que no conmuta,
Robertson deja un solo piso, el corchete. El gap que se mide es el exceso
sobre ese piso. En el par conjugado de dimensión `d` ese exceso es
exactamente `massSq(d) / (d − 1)²`, sin otro término.
-/

@[expose] public noncomputable section

open Real

namespace NS3ToStaggeredGap4

/-- Masa al cuadrado de la cadena: `C_N(d)² − 1`, la misma fórmula que `Gnomon.massSq`. -/
def massSq (d : ℕ) : ℝ :=
  Gnomon.CoherenceConstantSq d - 1

theorem massSq_three : massSq 3 = 0 := by
  unfold massSq
  rw [Gnomon.CoherenceConstantSq_three]
  norm_num

theorem massSq_four_eq : massSq 4 = (94 - 42 * Real.sqrt 5) / 5 := by
  unfold massSq
  rw [Gnomon.CoherenceConstantSq_four_eq]
  ring

theorem massSq_four_pos : 0 < massSq 4 := by
  unfold massSq
  linarith [Gnomon.one_lt_CoherenceConstantSq_four]

/-- Nodo de Yukawa: el coseno del ángulo fundamental `π / (d + 1)`.
Es la entrada `(0, 0)` del tensor `cos(π (k+1)(m+1) / (d+1))`. -/
def yukawaNode (d : ℕ) : ℝ :=
  Real.cos (Real.pi / ((d : ℝ) + 1))

/-- El mismo tensor, con el `δ` de la diagonal: coseno si `i = j`, cero si no. -/
def yukawaBridge (d : ℕ) (i j : Fin d) : ℝ :=
  if i = j then
    Real.cos (Real.pi * (i.val + 1 : ℝ) * (j.val + 1 : ℝ) / (d + 1 : ℝ))
  else
    0

theorem yukawaNode_eq_cos_theta (d : ℕ) :
    yukawaNode d = Real.cos (Gnomon.theta d) := by
  unfold yukawaNode Gnomon.theta Gnomon.Nreal
  rfl

theorem yukawaBridge_off {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    yukawaBridge d i j = 0 := by
  simp [yukawaBridge, h]

theorem yukawaBridge_diag (d : ℕ) (i : Fin d) :
    yukawaBridge d i i =
      Real.cos (Real.pi * (i.val + 1 : ℝ) * (i.val + 1 : ℝ) / (d + 1 : ℝ)) := by
  simp [yukawaBridge]

theorem yukawaBridge_first {d : ℕ} (hd : 0 < d) :
    yukawaBridge d ⟨0, hd⟩ ⟨0, hd⟩ = yukawaNode d := by
  rw [yukawaBridge_diag]
  unfold yukawaNode
  congr 1
  have hden : ((d : ℝ) + 1) = (d + 1 : ℝ) := by norm_num
  rw [hden]
  field_simp
  norm_num

/-- En `d = 3` el fluido está saturado: ángulo `π/4`, coseno `√2/2`, masa nula,
techo de Dirac luminal. -/
theorem saturation_at_three :
    Gnomon.theta 3 = Real.pi / 4 ∧
      Real.cos (Gnomon.theta 3) = Real.sqrt 2 / 2 ∧
      yukawaNode 3 = Real.sqrt 2 / 2 ∧
      massSq 3 = 0 ∧
      Real.sqrt (1 + (0 : ℝ) ^ 2) - |(0 : ℝ)| = 1 := by
  refine ⟨?_, ?_, ?_, massSq_three, DiracSpeed.speedLimit_zero⟩
  · unfold Gnomon.theta Gnomon.Nreal
    norm_num
  · rw [show Gnomon.theta 3 = Real.pi / 4 by
      unfold Gnomon.theta Gnomon.Nreal; norm_num]
    exact Real.cos_pi_div_four
  · rw [yukawaNode_eq_cos_theta, show Gnomon.theta 3 = Real.pi / 4 by
      unfold Gnomon.theta Gnomon.Nreal; norm_num]
    exact Real.cos_pi_div_four

/-- `cos(π/5) = φ/2`. El ángulo que abre `d = 4` es el de la unidad. -/
theorem cos_theta_four_eq_half_goldenRatio :
    Real.cos (Gnomon.theta 4) = Real.goldenRatio / 2 := by
  have hθ : Gnomon.theta 4 = Real.pi / 5 := by
    unfold Gnomon.theta Gnomon.Nreal
    norm_num
  rw [hθ, Real.cos_pi_div_five, Real.goldenRatio]
  ring

/-- Las dos patas de la unidad: suman `1`, y el conjugado es el inverso con signo. -/
theorem golden_legs :
    Real.goldenRatio + Real.goldenConj = 1 ∧
      Real.goldenConj = -Real.goldenRatio⁻¹ ∧
      Real.sinh (Real.log Real.goldenRatio) = 1 / 2 := by
  refine ⟨Real.goldenRatio_add_goldenConj, ?_, DiracSpeed.sinh_log_goldenRatio⟩
  exact (neg_eq_iff_eq_neg).mp Real.inv_goldenRatio.symm

/-- En `d = 4` el gap ya está abierto. El nodo de Yukawa es `φ/2`, la masa al
cuadrado es `(94 − 42√5)/5 > 0`, y la rapidez `1/2` de la unidad tiene techo `φ⁻¹`. -/
theorem staggered_gap_at_four :
    Gnomon.theta 4 = Real.pi / 5 ∧
      Real.cos (Gnomon.theta 4) = Real.goldenRatio / 2 ∧
      yukawaNode 4 = Real.goldenRatio / 2 ∧
      yukawaBridge 4 ⟨0, Nat.zero_lt_succ 3⟩ ⟨0, Nat.zero_lt_succ 3⟩ =
        Real.goldenRatio / 2 ∧
      massSq 4 = (94 - 42 * Real.sqrt 5) / 5 ∧
      0 < massSq 4 ∧
      Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) - |(1 / 2 : ℝ)| = Real.goldenRatio⁻¹ := by
  refine ⟨?_, cos_theta_four_eq_half_goldenRatio, ?_, ?_, massSq_four_eq,
    massSq_four_pos, DiracSpeed.speedLimit_half (m := 1 / 2) (by norm_num)⟩
  · unfold Gnomon.theta Gnomon.Nreal
    norm_num
  · rw [yukawaNode_eq_cos_theta]
    exact cos_theta_four_eq_half_goldenRatio
  · rw [yukawaBridge_first (Nat.zero_lt_succ 3), yukawaNode_eq_cos_theta]
    exact cos_theta_four_eq_half_goldenRatio

/-- El paso. `d = 3` saturado, masa nula, ángulo recto de `π/4`. `d = 4` con
ángulo `π/5`, Yukawa `φ/2` y masa positiva. La unidad cierra `φ + ψ = 1`. -/
theorem ns3_to_staggered_gap4 :
    (massSq 3 = 0 ∧ Real.cos (Gnomon.theta 3) = Real.sqrt 2 / 2) ∧
      (0 < massSq 4 ∧
        Real.cos (Gnomon.theta 4) = Real.goldenRatio / 2 ∧
        yukawaNode 4 = Real.cos (Gnomon.theta 4)) ∧
      Real.goldenRatio + Real.goldenConj = 1 := by
  obtain ⟨_, hcos3, _, hm3, _⟩ := saturation_at_three
  obtain ⟨_, hcos4, _, _, _, hpos, _⟩ := staggered_gap_at_four
  exact ⟨⟨hm3, hcos3⟩, ⟨hpos, hcos4, yukawaNode_eq_cos_theta 4⟩,
    Real.goldenRatio_add_goldenConj⟩

/-- El cuadrado escalonado. El cruce muere y la masa queda en `m² • 1`. -/
theorem staggered_mass_is_square {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (H S : Matrix n n R) (m : R)
    (hS : S * S = 1) (hanti : H * S + S * H = 0) :
    TauCeti.PuenteACDM.staggeredHamiltonian H S m *
        TauCeti.PuenteACDM.staggeredHamiltonian H S m =
      H * H + (m ^ 2) • (1 : Matrix n n R) :=
  TauCeti.PuenteACDM.staggeredHamiltonian_sq H S m hS hanti

/-- El signo no se tira: si `v` tiene autovalor `μ`, `S v` tiene `-μ`. -/
theorem staggered_keeps_the_minus {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (H S : Matrix n n R) (v : n → R) (μ : R)
    (hanti : H * S + S * H = 0) (hv : H.mulVec v = μ • v) :
    H.mulVec (S.mulVec v) = (-μ) • (S.mulVec v) :=
  TauCeti.PuenteACDM.neg_eigenvalue_of_anticommute H S v μ hanti hv

/-! ## El único gap que se mide -/

open CramerRao NRSInequality TransportPosition GramStep

/-- En cualquier Hilbert, el gap medible de un par es el exceso sobre el
corchete: `4 Var A · Var B − ‖⟨[A,B]⟩‖²`. -/
def measurableGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →ₗ[ℂ] E) (ψ : E) : ℝ :=
  4 * var A ψ * var B ψ - ‖commExpect A B ψ‖ ^ 2

/-- Ese exceso no es negativo. El piso de Robertson no deja otro hueco
por debajo del corchete. -/
theorem measurableGap_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →ₗ[ℂ] E} {ψ : E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hψ : ‖ψ‖ = 1) :
    0 ≤ measurableGap A B ψ := by
  unfold measurableGap
  linarith [robertson hA hB hψ]

/-- Dimensionar es medir. En el par conjugado `(T_d, P_d)` el gap de
Robertson–Schrödinger es exactamente el defecto dimensional
`massSq(d) / (d − 1)²`. La igualdad no deja otro término. -/
theorem measurable_gap_eq_dimensional {d : ℕ} (hd : 2 ≤ d) :
    variance (TdOp d) (maxCurrentState d) * variance (PdOp d) (maxCurrentState d) -
      (covariance (TdOp d) (PdOp d) (maxCurrentState d) ^ 2 +
        (commutatorConstant d / 2) ^ 2) =
      massSq d / ((d : ℝ) - 1) ^ 2 := by
  rw [gap_eq_defectGram hd, gramStep_gram hd, massSq]

/-- Ese gap se apaga solo en `d = 2` y `d = 3`. Desde `d = 4` ya no. -/
theorem measurable_gap_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) :
    variance (TdOp d) (maxCurrentState d) * variance (PdOp d) (maxCurrentState d) -
      (covariance (TdOp d) (PdOp d) (maxCurrentState d) ^ 2 +
        (commutatorConstant d / 2) ^ 2) = 0 ↔
      d = 2 ∨ d = 3 := by
  rw [gap_eq_defectGram hd]
  exact gramStep_gram_eq_zero_iff hd

/-! ## Chebyshev de segunda especie, nodos de Yukawa–Dougherty y umbral de Dirac -/

open Polynomial

/-- En `d = 2` el ángulo es `π/3`, el nodo de Yukawa es racional (`1/2`) y `massSq 2 = 0`. -/
theorem massSq_two : massSq 2 = 0 := by
  unfold massSq
  rw [Gnomon.CoherenceConstantSq_two]
  norm_num

/-- En `d = 2` el nodo de Yukawa es exactamente `1/2`. -/
theorem yukawaNode_two : yukawaNode 2 = 1 / 2 := by
  rw [yukawaNode_eq_cos_theta, show Gnomon.theta 2 = Real.pi / 3 by
    unfold Gnomon.theta Gnomon.Nreal; norm_num]
  exact Real.cos_pi_div_three

/-- Los polinomios de Chebyshev de segunda especie evaluados en el nodo de
Yukawa–Dougherty `cos(θ_d)` generan los modos seno de la cadena `P_d`. -/
theorem chebyshevU_eval_yukawaNode (d : ℕ) (n : ℤ) :
    (Chebyshev.U ℝ n).eval (yukawaNode d) * Real.sin (Gnomon.theta d) =
      Real.sin (((n : ℝ) + 1) * Gnomon.theta d) := by
  rw [yukawaNode_eq_cos_theta]
  exact Chebyshev.U_real_cos (Gnomon.theta d) n

/-- Para todo `d ≥ 1`, el nodo de Yukawa `cos(π / (d + 1))` es raíz del
polinomio de Chebyshev de segunda especie `U_d`. -/
theorem yukawaNode_is_chebyshevU_root {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.U ℝ (d : ℤ)).eval (yukawaNode d) = 0 := by
  have hθ_pos : 0 < Gnomon.theta d := by
    unfold Gnomon.theta Gnomon.Nreal
    positivity
  have hθ_lt_pi : Gnomon.theta d < Real.pi := by
    unfold Gnomon.theta Gnomon.Nreal
    have hd_pos : (1 : ℝ) < (d : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact div_lt_self Real.pi_pos hd_pos
  have hsin_ne : Real.sin (Gnomon.theta d) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hmul : (Chebyshev.U ℝ (d : ℤ)).eval (yukawaNode d) * Real.sin (Gnomon.theta d) = 0 := by
    rw [chebyshevU_eval_yukawaNode]
    have harg : (((d : ℤ) : ℝ) + 1) * Gnomon.theta d = Real.pi := by
      unfold Gnomon.theta Gnomon.Nreal
      have hden : (d : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    rw [harg, Real.sin_pi]
  exact (mul_eq_zero.mp hmul).resolve_right hsin_ne

/-- En `d = 3` (saturado), `√2/2` es raíz de `U_3`. -/
theorem chebyshevU_three_root :
    (Chebyshev.U ℝ 3).eval (Real.sqrt 2 / 2) = 0 := by
  have hnode : yukawaNode 3 = Real.sqrt 2 / 2 := by
    rw [yukawaNode_eq_cos_theta, show Gnomon.theta 3 = Real.pi / 4 by
      unfold Gnomon.theta Gnomon.Nreal; norm_num]
    exact Real.cos_pi_div_four
  rw [← hnode]
  simpa using yukawaNode_is_chebyshevU_root (d := 3) (by omega)

/-- En `d = 4` (primer gap positivo), `φ/2` es raíz de `U_4`. -/
theorem chebyshevU_four_root :
    (Chebyshev.U ℝ 4).eval (Real.goldenRatio / 2) = 0 := by
  have hnode : yukawaNode 4 = Real.goldenRatio / 2 := by
    rw [yukawaNode_eq_cos_theta]
    exact cos_theta_four_eq_half_goldenRatio
  rw [← hnode]
  simpa using yukawaNode_is_chebyshevU_root (d := 4) (by omega)

/-- Factor cuadrático exacto de `U_4` que aísla el nodo áureo `φ/2`. -/
theorem golden_yukawa_quadratic :
    4 * (yukawaNode 4) ^ 2 - 2 * yukawaNode 4 - 1 = 0 := by
  rw [yukawaNode_eq_cos_theta, cos_theta_four_eq_half_goldenRatio]
  have hφ : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  nlinarith

/-- Identidad de ángulo doble que liga la entrada diagonal del puente
trigonométrico con `yukawaNode`. -/
theorem cos_two_theta_eq_yukawaNode (d : ℕ) :
    Real.cos (2 * Gnomon.theta d) = 2 * (yukawaNode d) ^ 2 - 1 := by
  rw [yukawaNode_eq_cos_theta, Real.cos_two_mul]

/-- Umbral de velocidad de Dirac: el techo cae por debajo de `c = 1`
exactamente cuando la masa es positiva. -/
theorem dirac_speed_lt_one_iff_mass_pos (m : ℝ) :
    Real.sqrt (1 + m ^ 2) - |m| < 1 ↔ 0 < |m| :=
  DiracSpeed.speedLimit_lt_one_iff m

/-! ## Factores de escala `√2` (`d = 3`) y `φ` (`d = 4`) y suma geométrica -/

/-- En `d = 3`, el factor de escala `2 · cos(π/4)` es exactamente `√2`. -/
theorem two_mul_yukawaNode_three : 2 * yukawaNode 3 = Real.sqrt 2 := by
  rw [yukawaNode_eq_cos_theta, show Gnomon.theta 3 = Real.pi / 4 by
    unfold Gnomon.theta Gnomon.Nreal; norm_num, Real.cos_pi_div_four]
  ring

/-- En `d = 4`, el factor de escala `2 · cos(π/5)` es exactamente `φ`. -/
theorem two_mul_yukawaNode_four : 2 * yukawaNode 4 = Real.goldenRatio := by
  rw [yukawaNode_eq_cos_theta, cos_theta_four_eq_half_goldenRatio]
  ring

/-- La dimensión de escalamiento para razón `√2` es exactamente `2`. -/
theorem log_two_div_log_sqrt_two :
    Real.log 2 / Real.log (Real.sqrt 2) = 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hlog2]

/-- El denominador `φ - 1` es exactamente `φ⁻¹ = -ψ`. -/
theorem goldenRatio_sub_one_eq_inv :
    Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
  have h1 : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  have h2 : Real.goldenConj = -Real.goldenRatio⁻¹ :=
    (neg_eq_iff_eq_neg).mp Real.inv_goldenRatio.symm
  linarith

/-- Suma geométrica de razón `φ`:
`r₀ · ∑_{k<m} φ^k = r₀ · (φ^m - 1) / (φ - 1)`. -/
theorem golden_geom_sum (r₀ : ℝ) (m : ℕ) :
    r₀ * ∑ k ∈ Finset.range m, Real.goldenRatio ^ k =
      r₀ * ((Real.goldenRatio ^ m - 1) / (Real.goldenRatio - 1)) := by
  have hne : Real.goldenRatio ≠ 1 := ne_of_gt Real.one_lt_goldenRatio
  rw [geom_sum_eq hne]

/-- La dimensión de escalamiento `log 2 / log φ` es estrictamente menor que `2`
(porque `√2 < φ`). -/
theorem golden_dim_lt_two :
    Real.log 2 / Real.log Real.goldenRatio < 2 := by
  have hlog_sqrt : 0 < Real.log (Real.sqrt 2) := by
    rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hsqrt_lt_phi : Real.sqrt 2 < Real.goldenRatio := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hphi : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hgt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
    nlinarith [Real.sqrt_nonneg 2]
  have hlog_lt : Real.log (Real.sqrt 2) < Real.log Real.goldenRatio :=
    Real.log_lt_log (by positivity) hsqrt_lt_phi
  have hdiv : Real.log 2 / Real.log Real.goldenRatio <
      Real.log 2 / Real.log (Real.sqrt 2) :=
    div_lt_div_of_pos_left (Real.log_pos (by norm_num)) hlog_sqrt hlog_lt
  simpa [log_two_div_log_sqrt_two] using hdiv

end NS3ToStaggeredGap4
