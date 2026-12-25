/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Kakin.Particles.LatticeGauge.NS3ToStaggeredGap4
public import Kakin.Mathematics.Matrix.DiracChain
public import Kakin.Physlib.CondensedMatter.TightBindingChain.Basic
public import Kakin.ProbabilisticTheory.StarAlgebra.CovarianceForm
public import Kakin.QuantumMechanics.NRS3QuantumInformation.BitThreshold
public import Kakin.QuantumMechanics.NRS3QuantumInformation.HorizonCost
public import Kakin.Particles.LatticeGauge.KogutSusskindBridge
public import Kakin.Particles.LatticeGauge.DiracGapGaugeInvariant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Cadena unificada del Squatter Man (Electrón y Positrón)

Este módulo reúne en una sola cadena formal verificada en Lean 4 las cuatro piezas:

1. **Origen espectral de la masa (`NS3ToStaggeredGap4`)**: Sturm–Liouville discreto
   `θ_d = π / (d + 1)`, polinomios de Chebyshev de segunda especie `U_d(y_d) = 0`,
   exceso exacto de Robertson–Schrödinger `m²(d) / (d − 1)²`, saturación luminal en
   `d = 3` (`m²(3) = 0`, `y₃ = √2 / 2`, techo `1`) y apertura masiva en `d = 4`
   (`y₄ = φ / 2`, `m²(4) = (94 − 42√5) / 5 > 0`, `φ + ψ = 1`, `sinh(log φ) = 1 / 2`,
   techo `φ⁻¹`).
2. **Álgebra quiral escalonada (`DiracChain`)**: en cualquier anillo conmutativo,
   si `S² = 1` y `{H, S} = 0`, entonces `(H + m S)² = H² + m² 1`, `S H S = −H`, y el
   par quiral conserva el signo opuesto `μ ↔ −μ` con suma energética cero.
3. **Puente espectral de Dougherty (`DoughertyBridge`)**: covarianza
   `C(a, b) = Cov(a, b) + i ω⟦a, b⟧`, límite clásico `C(a, b) = C(b⋆, a⋆)` en el
   sector conmutativo, compresión diagonal `B_d(i, j) = δ_{ij} C(obs_i, obs_j) cos(...)`
   soldada directamente al nodo de Yukawa (`B_4(0, 0) = C(obs_0, obs_0) · φ / 2`), y
   definición de `GrandAttractorLimit`.
4. **Cadena de Yukawa escalonada sobre `TightBindingChain`**: con `4 ∣ N`,
   `ζ = ±i` aniquila el *hopping* `K` y el operador de subred `S` intercambia
   `φ_ζ ↔ φ_{-ζ}`. El **electrón (Squatter Man)** `ψ_e = φ_i + φ_{-i}` vive en los
   sitios pares (`S ψ_e = ψ_e`, `H_m ψ_e = (E₀ + y v) ψ_e`) y el **positrón**
   `ψ_p = φ_i − φ_{-i}` vive en los sitios impares (`S ψ_p = −ψ_p`,
   `H_m ψ_p = (E₀ − y v) ψ_p`). Son ortogonales, el hueco entre ellos mide exactamente
   `2 |y v|`, y el techo de Dirac cae por debajo de `c = 1` si y solo si `0 < |y v|`.

El teorema maestro `squatterMan_master_chain` sella toda la cadena en un solo enunciado.
-/

@[expose] public noncomputable section

namespace SquatterManUnifiedChain

/-! ## 1. Origen espectral de la masa (`d = 3` saturado vs. `d = 4` masivo) -/

/-- Resumen unificado de la transición de `d = 3` saturado a `d = 4` con masa abierta,
incluyendo raíces de Chebyshev `U_3` y `U_4`, cuadrática áurea, factores de escala
`2 y₃ = √2` y `2 y₄ = φ`, y dimensiones de escalamiento `log 2 / log √2 = 2` frente a
`log 2 / log φ < 2`. -/
theorem spectral_origin_d3_vs_d4 :
    (Gnomon.theta 3 = Real.pi / 4 ∧
      Real.cos (Gnomon.theta 3) = Real.sqrt 2 / 2 ∧
      NS3ToStaggeredGap4.yukawaNode 3 = Real.sqrt 2 / 2 ∧
      NS3ToStaggeredGap4.massSq 3 = 0 ∧
      Real.sqrt (1 + (0 : ℝ) ^ 2) - |(0 : ℝ)| = 1) ∧
    (Gnomon.theta 4 = Real.pi / 5 ∧
      Real.cos (Gnomon.theta 4) = Real.goldenRatio / 2 ∧
      NS3ToStaggeredGap4.yukawaNode 4 = Real.goldenRatio / 2 ∧
      NS3ToStaggeredGap4.yukawaBridge 4 ⟨0, Nat.zero_lt_succ 3⟩ ⟨0, Nat.zero_lt_succ 3⟩ =
        Real.goldenRatio / 2 ∧
      NS3ToStaggeredGap4.massSq 4 = (94 - 42 * Real.sqrt 5) / 5 ∧
      0 < NS3ToStaggeredGap4.massSq 4 ∧
      Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) - |(1 / 2 : ℝ)| = Real.goldenRatio⁻¹) ∧
    (Real.goldenRatio + Real.goldenConj = 1 ∧
      Real.goldenConj = -Real.goldenRatio⁻¹ ∧
      Real.sinh (Real.log Real.goldenRatio) = 1 / 2) ∧
    (Polynomial.Chebyshev.U ℝ 3).eval (Real.sqrt 2 / 2) = 0 ∧
    (Polynomial.Chebyshev.U ℝ 4).eval (Real.goldenRatio / 2) = 0 ∧
    4 * (NS3ToStaggeredGap4.yukawaNode 4) ^ 2 - 2 * NS3ToStaggeredGap4.yukawaNode 4 - 1 = 0 ∧
    2 * NS3ToStaggeredGap4.yukawaNode 3 = Real.sqrt 2 ∧
    2 * NS3ToStaggeredGap4.yukawaNode 4 = Real.goldenRatio ∧
    Real.log 2 / Real.log (Real.sqrt 2) = 2 ∧
    Real.log 2 / Real.log Real.goldenRatio < 2 ∧
    Real.goldenRatio - 1 = Real.goldenRatio⁻¹ :=
  ⟨NS3ToStaggeredGap4.saturation_at_three,
   NS3ToStaggeredGap4.staggered_gap_at_four,
   NS3ToStaggeredGap4.golden_legs,
   NS3ToStaggeredGap4.chebyshevU_three_root,
   NS3ToStaggeredGap4.chebyshevU_four_root,
   NS3ToStaggeredGap4.golden_yukawa_quadratic,
   NS3ToStaggeredGap4.two_mul_yukawaNode_three,
   NS3ToStaggeredGap4.two_mul_yukawaNode_four,
   NS3ToStaggeredGap4.log_two_div_log_sqrt_two,
   NS3ToStaggeredGap4.golden_dim_lt_two,
   NS3ToStaggeredGap4.goldenRatio_sub_one_eq_inv⟩

/-- En el par conjugado `(T_d, P_d)` (`d ≥ 2`), el exceso de Robertson–Schrödinger es
exactamente `m²(d) / (d − 1)²` y se anula si y solo si `d = 2` o `d = 3`. -/
theorem dimensional_gap_exact_and_vanishing {d : ℕ} (hd : 2 ≤ d) :
    NRSInequality.variance (TransportPosition.TdOp d) (NRSInequality.maxCurrentState d) *
        NRSInequality.variance (TransportPosition.PdOp d) (NRSInequality.maxCurrentState d) -
      (NRSInequality.covariance (TransportPosition.TdOp d) (TransportPosition.PdOp d)
          (NRSInequality.maxCurrentState d) ^ 2 +
        (NRSInequality.commutatorConstant d / 2) ^ 2) =
      NS3ToStaggeredGap4.massSq d / ((d : ℝ) - 1) ^ 2 ∧
    (NRSInequality.variance (TransportPosition.TdOp d) (NRSInequality.maxCurrentState d) *
        NRSInequality.variance (TransportPosition.PdOp d) (NRSInequality.maxCurrentState d) -
      (NRSInequality.covariance (TransportPosition.TdOp d) (TransportPosition.PdOp d)
          (NRSInequality.maxCurrentState d) ^ 2 +
        (NRSInequality.commutatorConstant d / 2) ^ 2) = 0 ↔
      d = 2 ∨ d = 3) :=
  ⟨NS3ToStaggeredGap4.measurable_gap_eq_dimensional hd,
   NS3ToStaggeredGap4.measurable_gap_eq_zero_iff hd⟩

/-- Los polinomios de Chebyshev de segunda especie evaluados en `y_d = cos(θ_d)` generan
los modos seno de la cadena `P_d`. -/
theorem chebyshev_generates_modes (d : ℕ) (n : ℤ) :
    (Polynomial.Chebyshev.U ℝ n).eval (NS3ToStaggeredGap4.yukawaNode d) *
      Real.sin (Gnomon.theta d) =
      Real.sin (((n : ℝ) + 1) * Gnomon.theta d) :=
  NS3ToStaggeredGap4.chebyshevU_eval_yukawaNode d n

/-- Para todo `d ≥ 1`, el nodo de Yukawa `y_d = cos(π / (d + 1))` es raíz de `U_d`. -/
theorem chebyshev_yukawa_root {d : ℕ} (hd : 1 ≤ d) :
    (Polynomial.Chebyshev.U ℝ (d : ℤ)).eval (NS3ToStaggeredGap4.yukawaNode d) = 0 :=
  NS3ToStaggeredGap4.yukawaNode_is_chebyshevU_root hd

/-! ## 2. Álgebra quiral escalonada en anillos conmutativos (`DiracChain`) -/

/-- En cualquier anillo conmutativo, si `S² = 1` y `{H, S} = 0`, el cuadrado de
`H + m S` elimina el cruce (`H² + m² 1`), la conjugación quiral invierte `H`, y todo
autovector `v` de autovalor `μ` tiene pareja `S v` de autovalor `−μ` con balance cero. -/
theorem chiral_staggered_algebra {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (H S : Matrix n n R) (m : R) (v : n → R) (μ M : R)
    (hS : S * S = 1) (hanti : H * S + S * H = 0) (hv : H.mulVec v = μ • v) :
    TauCeti.PuenteACDM.staggeredHamiltonian H S m *
        TauCeti.PuenteACDM.staggeredHamiltonian H S m =
      H * H + (m ^ 2) • (1 : Matrix n n R) ∧
    S * H * S = -H ∧
    H.mulVec (S.mulVec v) = (-μ) • (S.mulVec v) ∧
    μ + (-μ) = 0 ∧
    M + (-μ) = M - μ := by
  have hsq := TauCeti.PuenteACDM.staggeredHamiltonian_sq H S m hS hanti
  have hconj := TauCeti.PuenteACDM.chiral_conj_eq_neg H S hS hanti
  have hpair := TauCeti.PuenteACDM.chiral_pair_energy_balance H S v μ M hanti hv
  exact ⟨hsq, hconj, hpair.2.1, hpair.2.2.1, hpair.2.2.2⟩

/-! ## 3. Puente espectral de Dougherty (compresión diagonal) -/

section DoughertyBridge

open PhyslibAlpha.ProbabilisticTheory Filter Topology

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Tensor trigonométrico discreto en los nodos `π (k+1)(m+1) / (d+1)`. -/
def trigSpectralTensor (d : ℕ) (k m : Fin d) : ℝ :=
  Real.cos (Real.pi * (k.val + 1 : ℝ) * (m.val + 1 : ℝ) / (d + 1 : ℝ))

/-- `C(obs i, obs j)` por el coseno en la diagonal, y `0` fuera de ella. -/
def spectralCovarianceBridge
    (ω : AlgState A) (obs : ℕ → A) (d : ℕ) (i j : Fin d) : ℂ :=
  if i = j then
    ω.covarianceForm (obs i.val) (obs j.val) * (trigSpectralTensor d i j : ℂ)
  else
    0

/-- Observables que conmutan tienen corchete esperado nulo. -/
lemma bracket_eq_zero_of_comm (ω : AlgState A) (a b : selfAdjoint A)
    (h : (a : A) * (b : A) = (b : A) * (a : A)) : ω.bracket a b = 0 := by
  rw [AlgState.bracket, selfAdjoint.coe_bracket, h, sub_self, smul_zero]
  change (ω.toLinearMap 0).re = 0
  simp

/-- La covarianza real es simétrica cuando los observables conmutan. -/
lemma covariance_comm (ω : AlgState A) (a b : selfAdjoint A)
    (h : (a : A) * (b : A) = (b : A) * (a : A)) :
    ω.covariance a b = ω.covariance b a := by
  have hmul : ω (ω.fluctuation a * ω.fluctuation b) =
      ω (ω.fluctuation b * ω.fluctuation a) := by
    rw [ω.apply_fluctuation_mul, ω.apply_fluctuation_mul, h, mul_comm]
  simp only [AlgState.covariance, hmul]

/-- El sector conmutativo: `C(a, b)` es la covarianza real. -/
theorem covarianceForm_comm_eq_covariance (ω : AlgState A) (a b : selfAdjoint A)
    (h : (a : A) * (b : A) = (b : A) * (a : A)) :
    ω.covarianceForm a b = (ω.covariance a b : ℂ) := by
  rw [ω.covarianceForm_selfAdjoint, bracket_eq_zero_of_comm ω a b h, Complex.ofReal_zero, mul_zero,
    add_zero]

/-- Límite clásico: si `a` y `b` son observables y conmutan, `C(a, b) = C(b⋆, a⋆)`. -/
theorem newtonian_classical_limit (ω : AlgState A) (a b : selfAdjoint A)
    (h : (a : A) * (b : A) = (b : A) * (a : A)) :
    ω.covarianceForm a b = ω.covarianceForm (star (b : A)) (star (a : A)) := by
  rw [b.property.star_eq, a.property.star_eq,
    covarianceForm_comm_eq_covariance ω a b h,
    covarianceForm_comm_eq_covariance ω b a h.symm,
    covariance_comm ω a b h]

/-- Traza normalizada de la diagonal del puente. Es el enunciado del límite;
no es el teorema de Szegő de `nrs3-completude`. -/
def GrandAttractorLimit (ω : AlgState A) (obs : ℕ → A) (L : ℝ) : Prop :=
  Tendsto
    (fun d : ℕ =>
      (1 / (d : ℝ)) * ∑ i : Fin d, (spectralCovarianceBridge ω obs d i i).re)
    atTop (nhds L)

/-- El conjunto de Dougherty apaga todo elemento fuera de la diagonal (`i ≠ j`). -/
theorem spectralCovarianceBridge_off_diag (ω : AlgState A) (obs : ℕ → A)
    {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    spectralCovarianceBridge ω obs d i j = 0 := by
  simp [spectralCovarianceBridge, h]

/-- La primera entrada diagonal `(0, 0)` del puente de Dougherty coincide con
`C(obs 0, obs 0)` multiplicado por el nodo de Yukawa `y_d = cos(π / (d + 1))`. -/
theorem spectralCovarianceBridge_first (ω : AlgState A) (obs : ℕ → A)
    {d : ℕ} (hd : 0 < d) :
    spectralCovarianceBridge ω obs d ⟨0, hd⟩ ⟨0, hd⟩ =
      ω.covarianceForm (obs 0) (obs 0) * (NS3ToStaggeredGap4.yukawaNode d : ℂ) := by
  have htrig : trigSpectralTensor d ⟨0, hd⟩ ⟨0, hd⟩ = NS3ToStaggeredGap4.yukawaNode d := by
    unfold trigSpectralTensor NS3ToStaggeredGap4.yukawaNode
    congr 1
    simp only [Nat.cast_zero, zero_add, mul_one]
  simp only [spectralCovarianceBridge, ↓reduceIte, htrig]

/-- En `d = 4`, la primera entrada diagonal del puente de Dougherty queda fijada al
factor áureo `φ / 2`. -/
theorem dougherty_first_site_four (ω : AlgState A) (obs : ℕ → A) :
    spectralCovarianceBridge ω obs 4 ⟨0, Nat.zero_lt_succ 3⟩ ⟨0, Nat.zero_lt_succ 3⟩ =
      ω.covarianceForm (obs 0) (obs 0) * ((Real.goldenRatio / 2 : ℝ) : ℂ) := by
  rw [spectralCovarianceBridge_first ω obs (Nat.zero_lt_succ 3),
    NS3ToStaggeredGap4.yukawaNode_eq_cos_theta,
    NS3ToStaggeredGap4.cos_theta_four_eq_half_goldenRatio]

end DoughertyBridge

/-! ## 4. Cadena de Yukawa escalonada: Electrón (Squatter Man) y Positrón -/

section YukawaStaggered

open CondensedMatter TightBindingChain
open scoped InnerProductSpace ComplexConjugate

variable (T : TightBindingChain)

/-- Signo de subred `(-1)^n` del sitio `n`. -/
def sublatticeSign (n : Fin T.N) : ℂ := (-1) ^ (n : ℕ)

/-- Operador de subred `S = ∑ n, (-1)^n |n⟩⟨n|`. -/
def sublatticeOp : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  ∑ n : Fin T.N, sublatticeSign T n • |n⟩⟨n|

/-- Parte de *hopping* `K = T.hamiltonian - E0`. -/
def hoppingOp : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  T.hamiltonian - (T.E0 : ℂ) • LinearMap.id

/-- Hamiltoniano con masa escalonada `m`: `T.hamiltonian + m • S`. -/
def staggeredHamiltonian (m : ℝ) : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  T.hamiltonian + (m : ℂ) • sublatticeOp T

/-! ### Signos de subred -/

lemma sublatticeSign_mul_self (n : Fin T.N) : sublatticeSign T n * sublatticeSign T n = 1 := by
  rw [sublatticeSign, ← mul_pow]; norm_num

lemma conj_sublatticeSign (n : Fin T.N) : conj (sublatticeSign T n) = sublatticeSign T n := by
  simp [sublatticeSign]

lemma neg_one_pow_mod_of_even {N : ℕ} (hN : Even N) (a : ℕ) :
    (-1 : ℂ) ^ (a % N) = (-1) ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, hN.neg_one_pow, one_pow, one_mul]

lemma sublatticeSign_add_one (hN : Even T.N) (n : Fin T.N) :
    sublatticeSign T (n + 1) = -sublatticeSign T n := by
  simp only [sublatticeSign, Fin.val_add, neg_one_pow_mod_of_even hN, pow_add]
  rw [Fin.val_one', neg_one_pow_mod_of_even hN]
  ring

lemma sublatticeSign_sub_one (hN : Even T.N) (n : Fin T.N) :
    sublatticeSign T (n - 1) = -sublatticeSign T n := by
  have h := sublatticeSign_add_one T hN (n - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-! ### Acción sobre estados localizados -/

lemma sublatticeOp_apply_localizedState (n : Fin T.N) :
    sublatticeOp T |n⟩ = sublatticeSign T n • |n⟩ := by
  simp [sublatticeOp, localizedComp_apply_localizedState]

lemma hoppingOp_apply_localizedState (n : Fin T.N) :
    hoppingOp T |n⟩ = -(T.t : ℂ) • (|n + 1⟩ + |n - 1⟩) := by
  simp only [hoppingOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    hamiltonian_apply_localizedState]
  module

/-! ### Álgebra de operadores -/

lemma sublatticeOp_comp_self : sublatticeOp T ∘ₗ sublatticeOp T = LinearMap.id := by
  refine (localizedState (T := T)).toBasis.ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply,
    sublatticeOp_apply_localizedState, map_smul, smul_smul, sublatticeSign_mul_self, one_smul]

lemma sublatticeOp_comp_hoppingOp (hN : Even T.N) :
    sublatticeOp T ∘ₗ hoppingOp T = -(hoppingOp T ∘ₗ sublatticeOp T) := by
  refine (localizedState (T := T)).toBasis.ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.neg_apply,
    sublatticeOp_apply_localizedState, hoppingOp_apply_localizedState, map_smul, map_add,
    sublatticeSign_add_one T hN, sublatticeSign_sub_one T hN]
  module

lemma sublatticeOp_hermitian (ψ φ : T.HilbertSpace) :
    ⟪sublatticeOp T ψ, φ⟫_ℂ = ⟪ψ, sublatticeOp T φ⟫_ℂ := by
  simp only [sublatticeOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_sublatticeSign,
    localizedComp_adjoint]

lemma hoppingOp_hermitian (ψ φ : T.HilbertSpace) :
    ⟪hoppingOp T ψ, φ⟫_ℂ = ⟪ψ, hoppingOp T φ⟫_ℂ := by
  simp only [hoppingOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hamiltonian_hermitian]

/-- El hamiltoniano escalonado es hermítico. -/
theorem staggeredHamiltonian_hermitian (m : ℝ) (ψ φ : T.HilbertSpace) :
    ⟪staggeredHamiltonian T m ψ, φ⟫_ℂ = ⟪ψ, staggeredHamiltonian T m φ⟫_ℂ := by
  simp only [staggeredHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hamiltonian_hermitian, sublatticeOp_hermitian]

/-- Con masa nula se recupera la cadena de Physlib. -/
theorem staggeredHamiltonian_zero : staggeredHamiltonian T 0 = T.hamiltonian := by
  simp [staggeredHamiltonian]

lemma staggeredHamiltonian_sub_E0 (m : ℝ) (ψ : T.HilbertSpace) :
    staggeredHamiltonian T m ψ - (T.E0 : ℂ) • ψ = (m : ℂ) • sublatticeOp T ψ + hoppingOp T ψ := by
  simp only [staggeredHamiltonian, hoppingOp, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-! ### Gap espectral -/

lemma norm_sublatticeOp (ψ : T.HilbertSpace) : ‖sublatticeOp T ψ‖ = ‖ψ‖ := by
  have h : ‖sublatticeOp T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, sublatticeOp_hermitian,
      ← LinearMap.comp_apply, sublatticeOp_comp_self, LinearMap.id_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma re_inner_sublatticeOp_hoppingOp (hN : Even T.N) (ψ : T.HilbertSpace) :
    (⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ).re = 0 := by
  have h : ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ = -conj ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ := by
    calc ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ
        = ⟪ψ, (sublatticeOp T ∘ₗ hoppingOp T) ψ⟫_ℂ := by
          rw [sublatticeOp_hermitian, LinearMap.comp_apply]
      _ = -⟪ψ, hoppingOp T (sublatticeOp T ψ)⟫_ℂ := by
          rw [sublatticeOp_comp_hoppingOp T hN, LinearMap.neg_apply, LinearMap.comp_apply,
            inner_neg_right]
      _ = -⟪hoppingOp T ψ, sublatticeOp T ψ⟫_ℂ := by rw [hoppingOp_hermitian]
      _ = -conj ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ := by rw [inner_conj_symm]
  have h2 := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at h2
  linarith

/-- **Cota de gap:** `‖(H_m - E0) ψ‖² = m² ‖ψ‖² + ‖K ψ‖² ≥ m² ‖ψ‖²` (con `N` par). -/
theorem mass_mul_norm_le (hN : Even T.N) (m : ℝ) (ψ : T.HilbertSpace) :
    |m| * ‖ψ‖ ≤ ‖staggeredHamiltonian T m ψ - (T.E0 : ℂ) • ψ‖ := by
  rw [staggeredHamiltonian_sub_E0]
  have hsq := @norm_add_sq ℂ _ _ _ _ ((m : ℂ) • sublatticeOp T ψ) (hoppingOp T ψ)
  have hre : RCLike.re ((m : ℂ) * ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ) = 0 := by
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul, re_inner_sublatticeOp_hoppingOp T hN,
      mul_zero]
  rw [inner_smul_left, Complex.conj_ofReal, hre, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, norm_sublatticeOp] at hsq
  have h0 := norm_nonneg ((m : ℂ) • sublatticeOp T ψ + hoppingOp T ψ)
  have h1 : 0 ≤ |m| * ‖ψ‖ := mul_nonneg (abs_nonneg m) (norm_nonneg ψ)
  nlinarith [sq_nonneg ‖hoppingOp T ψ‖]

/-- **Gap espectral:** todo autovalor `E` de `H_m` cumple `|m| ≤ ‖E - E0‖`. -/
theorem mass_le_norm_eigenvalue_sub (hN : Even T.N) (m : ℝ) {E : ℂ} {ψ : T.HilbertSpace}
    (hψ : ψ ≠ 0) (hE : staggeredHamiltonian T m ψ = E • ψ) :
    |m| ≤ ‖E - T.E0‖ := by
  have h := mass_mul_norm_le T hN m ψ
  rw [hE, ← sub_smul, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hψ)

/-! ### Optimalidad del gap (`4 ∣ N`): ondas planas `φ_i`, `φ_{-i}` -/

/-- Onda plana `φ_ζ = ∑ n, ζ^n |n⟩`. Con `ζ = ±i` corresponde al modo `k a = ±π/2`. -/
def planeWave (ζ : ℂ) : T.HilbertSpace :=
  ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n⟩

lemma pow_mod_of_pow_eq_one {ζ : ℂ} {N : ℕ} (h : ζ ^ N = 1) (a : ℕ) :
    ζ ^ (a % N) = ζ ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, h, one_pow, one_mul]

lemma pow_val_add_one {ζ : ℂ} (h : ζ ^ T.N = 1) (n : Fin T.N) :
    ζ ^ ((n + 1 : Fin T.N) : ℕ) = ζ * ζ ^ (n : ℕ) := by
  rw [Fin.val_add, pow_mod_of_pow_eq_one h, Fin.val_one', pow_add,
    pow_mod_of_pow_eq_one h, pow_one, mul_comm]

lemma pow_val_sub_one {ζ : ℂ} (h : ζ ^ T.N = 1) (h2 : ζ ^ 2 = -1) (n : Fin T.N) :
    ζ ^ ((n - 1 : Fin T.N) : ℕ) = -ζ * ζ ^ (n : ℕ) := by
  have h1 := pow_val_add_one T h (n - 1)
  rw [sub_add_cancel] at h1
  rw [h1, ← mul_assoc, neg_mul, ← sq, h2]
  ring

lemma pow_N_eq_one_of_sq {ζ : ℂ} (h4 : 4 ∣ T.N) (h2 : ζ ^ 2 = -1) : ζ ^ T.N = 1 := by
  obtain ⟨k, hk⟩ := h4
  rw [hk, pow_mul, show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, h2]
  norm_num

/-- El *hopping* aniquila el modo `k a = ±π/2`: `ζ + ζ⁻¹ = 0` cuando `ζ² = -1`. -/
lemma hoppingOp_planeWave {ζ : ℂ} (h4 : 4 ∣ T.N) (h2 : ζ ^ 2 = -1) :
    hoppingOp T (planeWave T ζ) = 0 := by
  have hN := pow_N_eq_one_of_sq T h4 h2
  have e1 : ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n + 1⟩ =
      ∑ n : Fin T.N, (-ζ * ζ ^ (n : ℕ)) • (|n⟩ : T.HilbertSpace) := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin T.N))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Equiv.coe_addRight, pow_val_add_one T hN, ← mul_assoc, neg_mul, ← sq, h2]
    simp
  have e2 : ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n - 1⟩ =
      ∑ n : Fin T.N, (ζ * ζ ^ (n : ℕ)) • (|n⟩ : T.HilbertSpace) := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin T.N))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Equiv.subRight_apply, pow_val_sub_one T hN h2, ← mul_assoc, mul_neg, ← sq, h2]
    simp
  have hK : hoppingOp T (planeWave T ζ) = -(T.t : ℂ) •
      (∑ n : Fin T.N, ζ ^ (n : ℕ) • |n + 1⟩ + ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n - 1⟩) := by
    simp only [planeWave, map_sum, map_smul, hoppingOp_apply_localizedState, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by module
  rw [hK, e1, e2, ← Finset.sum_add_distrib]
  simp

/-- El operador de subred intercambia `φ_ζ ↔ φ_{-ζ}`. -/
lemma sublatticeOp_planeWave (ζ : ℂ) : sublatticeOp T (planeWave T ζ) = planeWave T (-ζ) := by
  simp only [planeWave, map_sum, map_smul, sublatticeOp_apply_localizedState, smul_smul,
    sublatticeSign]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm, ← mul_pow, neg_one_mul]

lemma inner_localizedState_planeWave (ζ : ℂ) (q : Fin T.N) :
    ⟪|q⟩, planeWave T ζ⟫_ℂ = ζ ^ (q : ℕ) := by
  simp only [planeWave, inner_sum, inner_smul_right, localizedState_orthonormal_eq_ite, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Estado del borde de banda: `ψ = φ_i + φ_{-i}` (soportado en sitios pares). -/
def bandEdgeState : T.HilbertSpace :=
  planeWave T Complex.I + planeWave T (-Complex.I)

lemma bandEdgeState_ne_zero : bandEdgeState T ≠ 0 := by
  intro h
  have h0 := congrArg (fun ψ => ⟪(|0⟩ : T.HilbertSpace), ψ⟫_ℂ) h
  simp only [bandEdgeState, inner_add_right, inner_localizedState_planeWave, Fin.val_zero,
    pow_zero, inner_zero_right] at h0
  norm_num at h0

/-- **Optimalidad:** con `4 ∣ N`, `E0 + m` es autovalor de `H_m`; el gap mide
exactamente `2 |m|`. -/
theorem staggeredHamiltonian_bandEdgeState (h4 : 4 ∣ T.N) (m : ℝ) :
    staggeredHamiltonian T m (bandEdgeState T) =
      ((T.E0 + m : ℝ) : ℂ) • bandEdgeState T := by
  have hK : hoppingOp T (bandEdgeState T) = 0 := by
    rw [bandEdgeState, map_add, hoppingOp_planeWave T h4 Complex.I_sq,
      hoppingOp_planeWave T h4 (by rw [neg_sq, Complex.I_sq]), add_zero]
  have hS : sublatticeOp T (bandEdgeState T) = bandEdgeState T := by
    rw [bandEdgeState, map_add, sublatticeOp_planeWave, sublatticeOp_planeWave, neg_neg,
      add_comm]
  have h := staggeredHamiltonian_sub_E0 T m (bandEdgeState T)
  rw [hS, hK, add_zero, sub_eq_iff_eq_add] at h
  rw [h, Complex.ofReal_add, add_smul, add_comm]

/-- **Gap exacto:** con `4 ∣ N` existe un autovalor a distancia exactamente `|m|` de `E0`,
así que la cota `mass_le_norm_eigenvalue_sub` es óptima. -/
theorem exists_eigenvalue_norm_sub_eq (h4 : 4 ∣ T.N) (m : ℝ) :
    ∃ (E : ℂ) (ψ : T.HilbertSpace), ψ ≠ 0 ∧ staggeredHamiltonian T m ψ = E • ψ ∧
      ‖E - T.E0‖ = |m| :=
  ⟨((T.E0 + m : ℝ) : ℂ), bandEdgeState T, bandEdgeState_ne_zero T,
    staggeredHamiltonian_bandEdgeState T h4 m, by
      rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]⟩

/-! ### Capa Yukawa -/

/-- Masa de Yukawa `|y v|`: semiancho del gap del hamiltoniano escalonado. -/
def yukawaMass (y v : ℝ) : ℝ := |y * v|

/-- Hamiltoniano de la cadena acoplada por Yukawa con VEV `v`: masa escalonada `y v`. -/
def yukawaHamiltonian (y v : ℝ) : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  staggeredHamiltonian T (y * v)

theorem yukawaHamiltonian_vev_zero (y : ℝ) : yukawaHamiltonian T y 0 = T.hamiltonian := by
  simp [yukawaHamiltonian, staggeredHamiltonian_zero]

theorem yukawaHamiltonian_hermitian (y v : ℝ) (ψ φ : T.HilbertSpace) :
    ⟪yukawaHamiltonian T y v ψ, φ⟫_ℂ = ⟪ψ, yukawaHamiltonian T y v φ⟫_ℂ :=
  staggeredHamiltonian_hermitian T (y * v) ψ φ

theorem yukawaMass_pos {y v : ℝ} (hy : y ≠ 0) (hv : v ≠ 0) : 0 < yukawaMass y v :=
  abs_pos.mpr (mul_ne_zero hy hv)

/-- **Gap de Yukawa:** ningún autovalor de `yukawaHamiltonian` cae a distancia menor que
`yukawaMass y v = |y v|` de `E0`; el gap mide al menos `2 |y v|`. -/
theorem yukawaMass_le_norm_eigenvalue_sub (hN : Even T.N) (y v : ℝ) {E : ℂ}
    {ψ : T.HilbertSpace} (hψ : ψ ≠ 0) (hE : yukawaHamiltonian T y v ψ = E • ψ) :
    yukawaMass y v ≤ ‖E - T.E0‖ :=
  mass_le_norm_eigenvalue_sub T hN (y * v) hψ hE

/-- **Gap de Yukawa exacto:** con `4 ∣ N` hay un autovalor a distancia exactamente
`yukawaMass y v` de `E0`; el gap mide `2 |y v|`. -/
theorem exists_eigenvalue_norm_sub_eq_yukawaMass (h4 : 4 ∣ T.N) (y v : ℝ) :
    ∃ (E : ℂ) (ψ : T.HilbertSpace), ψ ≠ 0 ∧ yukawaHamiltonian T y v ψ = E • ψ ∧
      ‖E - T.E0‖ = yukawaMass y v :=
  exists_eigenvalue_norm_sub_eq T h4 (y * v)

/-! ### Electrón (Squatter Man) y Positrón: los dos sectores exactos (`4 ∣ N`) -/

/-- **Electrón (Squatter Man):** `ψ_e = φ_i + φ_{-i}`, soportado en sitios pares (`S = +1`). -/
def electronState : T.HilbertSpace :=
  bandEdgeState T

/-- **Positrón:** `ψ_p = φ_i − φ_{-i}`, soportado en sitios impares (`S = −1`). -/
def positronState : T.HilbertSpace :=
  planeWave T Complex.I - planeWave T (-Complex.I)

lemma sublatticeOp_electronState :
    sublatticeOp T (electronState T) = electronState T := by
  rw [electronState, bandEdgeState, map_add, sublatticeOp_planeWave, sublatticeOp_planeWave,
    neg_neg, add_comm]

lemma sublatticeOp_positronState :
    sublatticeOp T (positronState T) = -positronState T := by
  rw [positronState, map_sub, sublatticeOp_planeWave, sublatticeOp_planeWave, neg_neg]
  abel

lemma hoppingOp_electronState (h4 : 4 ∣ T.N) :
    hoppingOp T (electronState T) = 0 := by
  rw [electronState, bandEdgeState, map_add, hoppingOp_planeWave T h4 Complex.I_sq,
    hoppingOp_planeWave T h4 (by rw [neg_sq, Complex.I_sq]), add_zero]

lemma hoppingOp_positronState (h4 : 4 ∣ T.N) :
    hoppingOp T (positronState T) = 0 := by
  rw [positronState, map_sub, hoppingOp_planeWave T h4 Complex.I_sq,
    hoppingOp_planeWave T h4 (by rw [neg_sq, Complex.I_sq]), sub_self]

/-- El electrón (Squatter Man) se anula en todos los sitios impares. -/
lemma inner_localizedState_electronState_of_odd (n : Fin T.N) (hn : Odd (n : ℕ)) :
    ⟪|n⟩, electronState T⟫_ℂ = 0 := by
  rw [electronState, bandEdgeState, inner_add_right, inner_localizedState_planeWave,
    inner_localizedState_planeWave, hn.neg_pow Complex.I, add_neg_cancel]

/-- El positrón se anula en todos los sitios pares. -/
lemma inner_localizedState_positronState_of_even (n : Fin T.N) (hn : Even (n : ℕ)) :
    ⟪|n⟩, positronState T⟫_ℂ = 0 := by
  rw [positronState, inner_sub_right, inner_localizedState_planeWave,
    inner_localizedState_planeWave, hn.neg_pow Complex.I, sub_self]

/-- Con `4 ∣ N`, el positrón es no nulo (su componente en el sitio `1` vale `2 i`). -/
lemma positronState_ne_zero (h4 : 4 ∣ T.N) : positronState T ≠ 0 := by
  have h1 : 1 < T.N := by
    obtain ⟨k, hk⟩ := h4
    have hne : T.N ≠ 0 := NeZero.ne T.N
    omega
  intro h
  have h0 := congrArg (fun ψ => ⟪(|⟨1, h1⟩⟩ : T.HilbertSpace), ψ⟫_ℂ) h
  simp only [positronState, inner_sub_right, inner_localizedState_planeWave, pow_one,
    sub_neg_eq_add, inner_zero_right] at h0
  have hI : (2 : ℂ) * Complex.I = 0 := by linear_combination h0
  exact (mul_eq_zero.mp hI).elim (by norm_num) Complex.I_ne_zero

/-- Con `4 ∣ N`, el electrón (Squatter Man) es autovector de `H_m` con energía `E₀ + m`. -/
theorem staggeredHamiltonian_electronState (h4 : 4 ∣ T.N) (m : ℝ) :
    staggeredHamiltonian T m (electronState T) =
      ((T.E0 + m : ℝ) : ℂ) • electronState T :=
  staggeredHamiltonian_bandEdgeState T h4 m

/-- Con `4 ∣ N`, el positrón es autovector de `H_m` con energía `E₀ − m`. -/
theorem staggeredHamiltonian_positronState (h4 : 4 ∣ T.N) (m : ℝ) :
    staggeredHamiltonian T m (positronState T) =
      ((T.E0 - m : ℝ) : ℂ) • positronState T := by
  have h := staggeredHamiltonian_sub_E0 T m (positronState T)
  rw [sublatticeOp_positronState, hoppingOp_positronState T h4, add_zero, smul_neg,
    sub_eq_iff_eq_add] at h
  rw [h, Complex.ofReal_sub, sub_smul]
  abel

/-- Con `4 ∣ N`, el electrón (Squatter Man) tiene energía `E₀ + y v` bajo `H_{yv}`. -/
theorem yukawaHamiltonian_electronState (h4 : 4 ∣ T.N) (y v : ℝ) :
    yukawaHamiltonian T y v (electronState T) =
      ((T.E0 + y * v : ℝ) : ℂ) • electronState T :=
  staggeredHamiltonian_electronState T h4 (y * v)

/-- Con `4 ∣ N`, el positrón tiene energía `E₀ − y v` bajo `H_{yv}`. -/
theorem yukawaHamiltonian_positronState (h4 : 4 ∣ T.N) (y v : ℝ) :
    yukawaHamiltonian T y v (positronState T) =
      ((T.E0 - y * v : ℝ) : ℂ) • positronState T :=
  staggeredHamiltonian_positronState T h4 (y * v)

/-- Electrón y positrón son ortogonales: pertenecen a los sectores `S = +1` y `S = −1`. -/
theorem electron_positron_orthogonal :
    ⟪electronState T, positronState T⟫_ℂ = 0 := by
  have h := sublatticeOp_hermitian T (electronState T) (positronState T)
  rw [sublatticeOp_electronState, sublatticeOp_positronState, inner_neg_right] at h
  have h2 : (2 : ℂ) * ⟪electronState T, positronState T⟫_ℂ = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- El hueco entre el sector electrón (`E₀ + y v`) y el sector positrón (`E₀ − y v`)
mide exactamente `2 |y v|`. -/
theorem electron_positron_gap_width (y v : ℝ) :
    ‖((T.E0 + y * v : ℝ) : ℂ) - ((T.E0 - y * v : ℝ) : ℂ)‖ = 2 * yukawaMass y v := by
  have hdiff : ((T.E0 + y * v : ℝ) : ℂ) - ((T.E0 - y * v : ℝ) : ℂ) =
      ((2 * (y * v) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), yukawaMass]

/-- El umbral subluminal de Dirac vale para electrón y positrón porque solo depende de
`|m| = |y v|`. -/
theorem electron_positron_speed_limit (y v : ℝ) :
    Real.sqrt (1 + (yukawaMass y v) ^ 2) - |yukawaMass y v| < 1 ↔ 0 < yukawaMass y v := by
  simpa [yukawaMass, abs_of_nonneg (abs_nonneg (y * v))] using
    NS3ToStaggeredGap4.dirac_speed_lt_one_iff_mass_pos (yukawaMass y v)

end YukawaStaggered

/-! ## 5. Teorema maestro de toda la cadena -/

section MasterChain

open CondensedMatter TightBindingChain PhyslibAlpha.ProbabilisticTheory
open scoped InnerProductSpace

/-- **Teorema maestro unificado del Squatter Man:**

1. **Origen espectral:** `d = 3` saturado (`m²(3) = 0`, `y₃ = √2 / 2`, `U₃(y₃) = 0`,
   techo `1`) pasa a `d = 4` masivo (`y₄ = φ / 2`, `U₄(y₄) = 0`,
   `m²(4) = (94 − 42√5) / 5 > 0`, `φ + ψ = 1`, `sinh(log φ) = 1 / 2`, techo `φ⁻¹`).
2. **Compresión de Dougherty:** fuera de la diagonal `B₄(i, j) = 0`, y en `(0, 0)`
   `B₄(0, 0) = C(obs 0, obs 0) · (φ / 2)`.
3. **Cota espectral de Yukawa:** todo autovalor `E` de `H_{yv}` cumple `|y v| ≤ ‖E − E₀‖`.
4. **Electrón (Squatter Man):** `ψ_e ≠ 0`, `S ψ_e = ψ_e`, `K ψ_e = 0`,
   `H_{yv} ψ_e = (E₀ + y v) ψ_e`.
5. **Positrón:** `ψ_p ≠ 0`, `S ψ_p = −ψ_p`, `K ψ_p = 0`,
   `H_{yv} ψ_p = (E₀ − y v) ψ_p`.
6. **Cierre:** `⟪ψ_e, ψ_p⟫ = 0`, hueco exacto `2 |y v|`, y techo subluminal
   `√(1 + |y v|²) − |y v| < 1 ↔ 0 < |y v|`. -/
theorem squatterMan_master_chain
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (ω : AlgState A) (obs : ℕ → A)
    (T : TightBindingChain) (h4 : 4 ∣ T.N) (y v : ℝ) :
    (NS3ToStaggeredGap4.massSq 3 = 0 ∧
      NS3ToStaggeredGap4.yukawaNode 3 = Real.sqrt 2 / 2 ∧
      (Polynomial.Chebyshev.U ℝ 3).eval (Real.sqrt 2 / 2) = 0 ∧
      Real.sqrt (1 + (0 : ℝ) ^ 2) - |(0 : ℝ)| = 1) ∧
    (NS3ToStaggeredGap4.yukawaNode 4 = Real.goldenRatio / 2 ∧
      (Polynomial.Chebyshev.U ℝ 4).eval (Real.goldenRatio / 2) = 0 ∧
      NS3ToStaggeredGap4.massSq 4 = (94 - 42 * Real.sqrt 5) / 5 ∧
      0 < NS3ToStaggeredGap4.massSq 4 ∧
      Real.goldenRatio + Real.goldenConj = 1 ∧
      Real.sinh (Real.log Real.goldenRatio) = 1 / 2 ∧
      Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) - |(1 / 2 : ℝ)| = Real.goldenRatio⁻¹) ∧
    ((∀ i j : Fin 4, i ≠ j → spectralCovarianceBridge ω obs 4 i j = 0) ∧
      spectralCovarianceBridge ω obs 4 ⟨0, Nat.zero_lt_succ 3⟩ ⟨0, Nat.zero_lt_succ 3⟩ =
        ω.covarianceForm (obs 0) (obs 0) * ((Real.goldenRatio / 2 : ℝ) : ℂ)) ∧
    (∀ (E : ℂ) (ψ : T.HilbertSpace), ψ ≠ 0 →
      yukawaHamiltonian T y v ψ = E • ψ → yukawaMass y v ≤ ‖E - T.E0‖) ∧
    (electronState T ≠ 0 ∧
      sublatticeOp T (electronState T) = electronState T ∧
      hoppingOp T (electronState T) = 0 ∧
      yukawaHamiltonian T y v (electronState T) =
        ((T.E0 + y * v : ℝ) : ℂ) • electronState T) ∧
    (positronState T ≠ 0 ∧
      sublatticeOp T (positronState T) = -positronState T ∧
      hoppingOp T (positronState T) = 0 ∧
      yukawaHamiltonian T y v (positronState T) =
        ((T.E0 - y * v : ℝ) : ℂ) • positronState T) ∧
    (⟪electronState T, positronState T⟫_ℂ = 0 ∧
      ‖((T.E0 + y * v : ℝ) : ℂ) - ((T.E0 - y * v : ℝ) : ℂ)‖ = 2 * yukawaMass y v ∧
      (Real.sqrt (1 + (yukawaMass y v) ^ 2) - |yukawaMass y v| < 1 ↔
        0 < yukawaMass y v)) := by
  have hN : Even T.N := by
    obtain ⟨k, hk⟩ := h4
    exact ⟨2 * k, by omega⟩
  obtain ⟨_, _, hy3, hm3, hlim3⟩ := NS3ToStaggeredGap4.saturation_at_three
  obtain ⟨_, _, hy4, _, hm4eq, hm4pos, hlim4⟩ := NS3ToStaggeredGap4.staggered_gap_at_four
  obtain ⟨hlegs, _, hsinh⟩ := NS3ToStaggeredGap4.golden_legs
  refine ⟨⟨hm3, hy3, NS3ToStaggeredGap4.chebyshevU_three_root, hlim3⟩,
    ⟨hy4, NS3ToStaggeredGap4.chebyshevU_four_root, hm4eq, hm4pos, hlegs, hsinh, hlim4⟩,
    ⟨fun _ _ h => spectralCovarianceBridge_off_diag ω obs h,
      dougherty_first_site_four ω obs⟩,
    fun _ _ hψ hE => yukawaMass_le_norm_eigenvalue_sub T hN y v hψ hE,
    ⟨bandEdgeState_ne_zero T, sublatticeOp_electronState T, hoppingOp_electronState T h4,
      yukawaHamiltonian_electronState T h4 y v⟩,
    ⟨positronState_ne_zero T h4, sublatticeOp_positronState T, hoppingOp_positronState T h4,
      yukawaHamiltonian_positronState T h4 y v⟩,
    ⟨electron_positron_orthogonal T, electron_positron_gap_width T y v,
      electron_positron_speed_limit y v⟩⟩

/-- Instanciación directa del teorema maestro en `d = 4` con el nodo de Yukawa
`y₄ = φ / 2` y el VEV de rapidez áurea `v = sinh(log φ) = 1 / 2`. -/
theorem squatterMan_master_chain_d4
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (ω : AlgState A) (obs : ℕ → A)
    (T : TightBindingChain) (h4 : 4 ∣ T.N) :
    let y₄ := NS3ToStaggeredGap4.yukawaNode 4
    let v₄ := Real.sinh (Real.log Real.goldenRatio)
    y₄ * v₄ = Real.goldenRatio / 4 ∧
    spectralCovarianceBridge ω obs 4 ⟨0, Nat.zero_lt_succ 3⟩ ⟨0, Nat.zero_lt_succ 3⟩ =
      ω.covarianceForm (obs 0) (obs 0) * (y₄ : ℂ) ∧
    yukawaHamiltonian T y₄ v₄ (electronState T) =
      ((T.E0 + Real.goldenRatio / 4 : ℝ) : ℂ) • electronState T ∧
    yukawaHamiltonian T y₄ v₄ (positronState T) =
      ((T.E0 - Real.goldenRatio / 4 : ℝ) : ℂ) • positronState T ∧
    ‖((T.E0 + y₄ * v₄ : ℝ) : ℂ) - ((T.E0 - y₄ * v₄ : ℝ) : ℂ)‖ = Real.goldenRatio / 2 ∧
    0 < yukawaMass y₄ v₄ := by
  have hy4 : NS3ToStaggeredGap4.yukawaNode 4 = Real.goldenRatio / 2 := by
    rw [NS3ToStaggeredGap4.yukawaNode_eq_cos_theta,
      NS3ToStaggeredGap4.cos_theta_four_eq_half_goldenRatio]
  have hv4 : Real.sinh (Real.log Real.goldenRatio) = 1 / 2 :=
    DiracSpeed.sinh_log_goldenRatio
  have hprod : NS3ToStaggeredGap4.yukawaNode 4 * Real.sinh (Real.log Real.goldenRatio) =
      Real.goldenRatio / 4 := by
    rw [hy4, hv4]
    ring
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  refine ⟨hprod, spectralCovarianceBridge_first ω obs (Nat.zero_lt_succ 3), ?_, ?_, ?_, ?_⟩
  · simpa [hprod] using
      yukawaHamiltonian_electronState T h4
        (NS3ToStaggeredGap4.yukawaNode 4) (Real.sinh (Real.log Real.goldenRatio))
  · simpa [hprod] using
      yukawaHamiltonian_positronState T h4
        (NS3ToStaggeredGap4.yukawaNode 4) (Real.sinh (Real.log Real.goldenRatio))
  · rw [electron_positron_gap_width, yukawaMass, hprod, abs_of_pos (by positivity)]
    ring
  · rw [yukawaMass, hprod]
    exact abs_pos.mpr (by positivity)

end MasterChain

/-! ## 6. Puente horizonte–jauge y separación de cotas (sin gluones para el electrón) -/

section HorizonGaugeBridge

open CondensedMatter TightBindingChain PhyslibAlpha.ProbabilisticTheory
open scoped InnerProductSpace

/-- Cota combinada entre la brecha unificada del sector de norma/gluones (`totalUnifiedGap`)
y el semiancho quiral autónomo del par electrón–positrón (`yukawaMass`).
Ambas cotas son independientes: el electrón (Squatter Man) obtiene su masa `m = y v` y su
techo subluminal `√(1 + m²) − |m| < 1` por acoplamiento quiral interno de subred (`{K, S} = 0`),
sin interactuar con la tensión de cuerda gluónica `Δ_glue = σ R`. -/
def combinedGaugeFermionGap
    (ks : KogutSusskindBridge.KogutSusskindParams) (L σ : ℝ) (R : ℕ) (y v : ℝ) : ℝ :=
  min (KogutSusskindBridge.totalUnifiedGap ks L σ R) (yukawaMass y v)

/-- Positividad estricta de la brecha combinada (jauge + fermión quiral autónomo). -/
theorem combinedGaugeFermionGap_pos
    (ks : KogutSusskindBridge.KogutSusskindParams) (L : ℝ) (hL : 0 < L)
    (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    {y v : ℝ} (hy : y ≠ 0) (hv : v ≠ 0) :
    0 < combinedGaugeFermionGap ks L σ R y v :=
  lt_min (KogutSusskindBridge.totalUnifiedGap_pos ks L hL σ hσ R hR) (yukawaMass_pos hy hv)

/-- **Puente horizonte–jauge–Squatter Man con separación explícita de cotas:**

1. **Puerta de bits del horizonte (`d ≥ 4`):** la constante `C_M(d)` se abre en `d ≥ 4`,
   una frontera de área `A ≥ a₀` porta al menos un bit de Bekenstein (`S(a₀) = k_B log 2`),
   y borrar un bit al horizonte cuesta energía `0 < horizonBitEnergy ≤ Q`.
2. **Sector de norma / gluones y Dirac transversal:** `totalUnifiedGap ks L σ R > 0`
   (Kogut–Susskind, tensión de cuerda `Δ_glue = σ R`, piso transversal) y todo autovalor de
   `LatticeFiberDirac.dirac` cumple `1/2 ≤ |E|`.
3. **Sector fermiónico quiral Squatter Man (`d = 4`, autónomo sin gluones):** `m²(3) = 0`,
   `0 < m²(4)`, compresión diagonal de Dougherty en `B₄(0, 0) = C(obs 0, obs 0) · (φ / 2)`,
   electrón `ψ_e` (`S = +1`, `K = 0`, `E₀ + y v`), positrón `ψ_p` (`S = −1`, `K = 0`,
   `E₀ − y v`), ortogonalidad `⟪ψ_e, ψ_p⟫ = 0`, hueco exacto `2 |y v|` y techo subluminal
   `√(1 + |y v|²) − |y v| < 1 ↔ 0 < |y v|`.
4. **Separación de cotas:** `0 < combinedGaugeFermionGap ks L σ R y v`. -/
theorem squatterMan_horizon_gauge_bridge
    {A_alg : Type*} [Ring A_alg] [StarRing A_alg] [Algebra ℂ A_alg] [StarModule ℂ A_alg]
    (ω : AlgState A_alg) (obs : ℕ → A_alg)
    {kB G hbar c H Q A L σ y v : ℝ}
    (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (hH : 0 < H)
    (hL : 0 < L) (hσ : 0 < σ) (hy : y ≠ 0) (hv : v ≠ 0)
    {d R : ℕ} (hd4 : 4 ≤ d) (hR : 0 < R)
    (ks : KogutSusskindBridge.KogutSusskindParams)
    (T : TightBindingChain) (h4 : 4 ∣ T.N)
    (hArea : NRS3QuantumInformation.HorizonCost.bitArea G hbar c ≤ A)
    (hQ : NRS3QuantumInformation.HorizonCost.tGH kB hbar H *
      NRS3QuantumInformation.HorizonCost.bhEntropy kB G hbar c
        (NRS3QuantumInformation.HorizonCost.bitArea G hbar c) ≤ Q) :
    -- 1. Puerta de bits del horizonte (d ≥ 4)
    (0 < NRS3QuantumInformation.BitThreshold.CM d ∧
      1 ≤ NRS3QuantumInformation.BitThreshold.bitsAvailable G hbar c d A ∧
      NRS3QuantumInformation.HorizonCost.bhEntropy kB G hbar c
        (NRS3QuantumInformation.HorizonCost.bitArea G hbar c) = kB * Real.log 2 ∧
      0 < NRS3QuantumInformation.HorizonCost.horizonBitEnergy G hbar c H ∧
      NRS3QuantumInformation.HorizonCost.horizonBitEnergy G hbar c H ≤ Q) ∧
    -- 2. Sector de norma / gluones y Dirac transversal
    (0 < KogutSusskindBridge.totalUnifiedGap ks L σ R ∧
      ∀ {E : ℝ} {χ : LatticeFiberDirac.H}, χ ≠ 0 →
        LatticeFiberDirac.dirac χ = (E : ℂ) • χ → (1 / 2 : ℝ) ≤ |E|) ∧
    -- 3. Sector fermiónico quiral Squatter Man (d = 4, autónomo sin gluones)
    (NS3ToStaggeredGap4.massSq 3 = 0 ∧
      0 < NS3ToStaggeredGap4.massSq 4 ∧
      spectralCovarianceBridge ω obs 4 ⟨0, Nat.zero_lt_succ 3⟩ ⟨0, Nat.zero_lt_succ 3⟩ =
        ω.covarianceForm (obs 0) (obs 0) * ((Real.goldenRatio / 2 : ℝ) : ℂ) ∧
      (electronState T ≠ 0 ∧
        sublatticeOp T (electronState T) = electronState T ∧
        hoppingOp T (electronState T) = 0 ∧
        yukawaHamiltonian T y v (electronState T) =
          ((T.E0 + y * v : ℝ) : ℂ) • electronState T) ∧
      (positronState T ≠ 0 ∧
        sublatticeOp T (positronState T) = -positronState T ∧
        hoppingOp T (positronState T) = 0 ∧
        yukawaHamiltonian T y v (positronState T) =
          ((T.E0 - y * v : ℝ) : ℂ) • positronState T) ∧
      ⟪electronState T, positronState T⟫_ℂ = 0 ∧
      ‖((T.E0 + y * v : ℝ) : ℂ) - ((T.E0 - y * v : ℝ) : ℂ)‖ = 2 * yukawaMass y v ∧
      (Real.sqrt (1 + (yukawaMass y v) ^ 2) - |yukawaMass y v| < 1 ↔
        0 < yukawaMass y v)) ∧
    -- 4. Separación de cotas positivas (jauge vs. fermión quiral)
    0 < combinedGaugeFermionGap ks L σ R y v := by
  have hd2 : 2 ≤ d := le_trans (by norm_num) hd4
  obtain ⟨h3, h4spec, hD, _, he, hp, hclose⟩ := squatterMan_master_chain ω obs T h4 y v
  refine ⟨⟨(NRS3QuantumInformation.BitThreshold.gate_iff hd2).mpr hd4,
      (NRS3QuantumInformation.BitThreshold.one_le_bitsAvailable_iff hG hhb hc hd2 A).mpr
        ⟨hd4, hArea⟩,
      NRS3QuantumInformation.HorizonCost.bhEntropy_bitArea hkB hG hhb hc,
      NRS3QuantumInformation.HorizonCost.horizonBitEnergy_pos hG hhb hc hH,
      NRS3QuantumInformation.HorizonCost.erase_bit_costs_horizonBitEnergy hkB hG hhb hc hQ⟩,
    ⟨KogutSusskindBridge.totalUnifiedGap_pos ks L hL σ hσ R hR,
      fun hχ hE => DiracGapGaugeInvariant.dirac_gap_free_instance hχ hE⟩,
    ⟨h3.1, h4spec.2.2.2.1, hD.2, he, hp, hclose.1, hclose.2.1, hclose.2.2⟩,
    combinedGaugeFermionGap_pos ks L hL σ hσ R hR hy hv⟩

end HorizonGaugeBridge


end SquatterManUnifiedChain
