/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Kakin.Physlib.CondensedMatter.TightBindingChain.Basic
public import Kakin.Particles.LatticeGauge.KogutSusskind
public import Kakin.Particles.LatticeGauge.KogutSusskindGap
public import Kakin.Particles.LatticeGauge.KogutSusskindSpectrum
public import Kakin.Particles.LatticeGauge.KogutSusskindBridge
public import Kakin.Particles.LatticeGauge.DiracGapGaugeInvariant
public import Kakin.Particles.LatticeGauge.NS3ToStaggeredGap4
public import Kakin.Particles.LatticeGauge.SquatterManUnifiedChain
public import Kakin.Particles.LatticeGauge.Z2WilsonAreaLaw
public import Kakin.NRS3Independent.D25_DimensionalQuantum
public import Kakin.CondensedMatter.TightBindingChain.Open.Basic
public import Kakin.CondensedMatter.TightBindingChain.MaxCurrentState.FluctuationAngle
public import Kakin.Relativity.Fermions.Dirac.MinimalDimension
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Módulo unificado: Amarre fuerte + Yukawa escalonado + Kogut–Susskind + Puente Gauge–Dirac (`d = 4`)

Este módulo conecta en una sola compilación (sin `sorry`, sin `axiom`, sin `set_option` de
relajación) los tres sectores formalizados en `Kakin` junto con el puente gauge–Dirac transversal
y el análisis explícito de la dependencia dimensional en `d = 4` y del límite `V, L → ∞`:

1. **Sector de amarre fuerte (`TightBindingChain`)**: espectro exacto
   `E(k) = E₀ - 2 t cos(k a)` (`hasEigenvalue_hamiltonian_iff`) y cota de banda `‖E - E₀‖ ≤ 2 |t|`.
2. **Sector fermiónico quiral / Yukawa escalonado (`SquatterManUnifiedChain`)**:
   involución `S² = id`, anticonmutación `{S, K} = 0` (`N` par), recuperación de `T.hamiltonian`
   para `v = 0`, cota inferior `|y v| ≤ ‖E - E₀‖` y optimalidad exacta `2 |y v|` (`4 ∣ N`)
   con los estados electrón (`S = +1`) y positrón (`S = -1`).
3. **Sector gauge Kogut–Susskind y ley de área de Wilson**:
   conmutación e idempotencia de `elecProj` y `elec`, cuantización entera de los autovalores de
   `elecTotal` (`k ∈ ℕ`, `1 ≤ k ≤ |δ × ι|` en estados de suma cero), simetría, no negatividad,
   ley de Gauss, `spectral_gap`, `stringTension` y `glueballGap`.
4. **Costura dinámica (Peierls `U(1)` + Yukawa escalonado + Kogut–Susskind)**:
   sobre el espacio producto `CoupledSpace ι δ G T := EuclideanSpace ℂ (Conf ι δ G × Fin T.N)`,
   con acoplamiento de Peierls `u : Fin T.N → ℂ` en el *hopping* (en particular inducido por una
   representación unitaria `ρ₁ : G →* U(1)`), se prueban:
   - hermiticidad de `coupledHamiltonian` y del operador positivo `coupledEnergyOp`;
   - recuperación exacta del sector libre `T.hamiltonian` cuando `v = 0`, `lB = 0`, `u ≡ 1`;
   - ley de Gauss acoplada exacta (`coupledHamiltonian_gauss`, `coupledEnergyOp_gauss`);
   - anticonmutación `{S, K_u} = 0` y cota inferior `|y v|` independiente de los enlaces `u`;
   - cotas inferiores espectrales de `coupledEnergyOp` y `coupledHamiltonian` en estados
     gauge-excitados.
5. **Puente unificado de cuatro sectores (`unified_four_sector_master_bridge`)**:
   combina el sector libre, Kogut–Susskind, la costura dinámica y el operador Dirac transversal
   con enlaces `PureU1GaugeLink` en `ℤ³ × ZMod 3` bajo `unifiedMasterGap > 0`.
6. **Dependencia dimensional en `d`, conexión con `Ad` de Mathlib / `Spacetime := EuclideanSpace ℝ (Fin 4)`,
   ley de área de Wilson uniforme en el volumen (`Z2WilsonAreaLaw`) y sutura de fibra (`FibreSurgery`)**:
   - se identifica explícitamente `TransportPosition.Ad d = (SimpleGraph.pathGraph d).adjMatrix ℂ`
     (`Ad_eq_mathlib_pathGraph_adjMatrix`), su unicidad desde `PathUniqueness.LocalChannel`
     (`localChannel_adjMatrix_eq_Ad`), su aparición en la cadena abierta
     (`openTightBinding_matrix_uses_Ad`), y que la misma `d : ℕ` indexa `Ad d`, `Hd d` y
     `EuclideanSpace ℝ (Fin d)` (`same_d_Ad_and_euclideanSpace`);
   - se demuestra la necesidad de `Ad` fuera de la diagonal frente a matrices diagonales
     (`diagonal_commutes_with_Pd`), la minimalidad `IsLeast` y unicidad `d = 4` para
     `GramStep.defectGram`, `DimensionalQuantum.dimQuantum` y `Fermion.Dirac.IsCliffordFamily`
     (`ad_mathlib_necessary_for_R4`, `unique_d_from_Ad`);
   - se demuestra el carácter continuo infinito y la invariancia de escala de `ℝ⁴`
     (`spacetime_continuous_infinite`, `spacetime_scale_invariance`), la invariancia de escala
     del cuanto dimensional en `d = 4` (`tightBinding_d4_scale_invariant`), y la saturación
     exacta `transverseFloor L = 1 / 2` bajo `a = L → 0⁺` (`transverseFloor_a_eq_L_nhdsGT_zero`,
     `a_eq_L_fixed_scale_R4`);
   - se integra la ley de área de Wilson **uniforme en el volumen** para cualquier caja cúbica
     `A × B × C` (`Z2WilsonAreaLaw`, grado local `Δ ≤ 12` demostrado por teorema) y su puente
     espectral de matriz de transferencia (`wilson_area_law_uniform_in_volume`,
     `wilson_area_law_canonical_strong_coupling`, `transfer_hamiltonian_gap_from_area_law`);
   - se integra la sutura de fibra uniforme en todo `d ≥ 3` con `a = L / (d - 1)`
     (`fibreMassSq_strictMonoOn`, `fibreMassSq_four_le`, `fibreMassSq_lt_szego`,
     `defectGram_div_step_sq`, `fibreMassFn_floor_uniform_in_d`,
     `fibreTransverseFloor_a_eq_L_nhdsGT_zero`);
   - todo cierra en el teorema maestro puro `unified_wilson_area_law_d4_master_theorem`, sin
     estructuras de hipótesis externas de volumen.
-/

@[expose] public noncomputable section

namespace UnifiedGaugeYukawaTightBinding

open Complex Finset Filter Topology
open CondensedMatter TightBindingChain
open KogutSusskind KogutSusskindGap KogutSusskindSpectrum
open scoped InnerProductSpace ComplexConjugate

/-! ## 1. Sector de amarre fuerte (`TightBindingChain`) -/

/-- Enlace directo al espectro exacto del operador de amarre fuerte de Physlib:
los autovalores de `T.hamiltonian` son exactamente `E₀ - 2 t cos(k a)`. -/
theorem tightBinding_spectrum_iff (T : TightBindingChain) (E : ℂ) :
    Module.End.HasEigenvalue T.hamiltonian E ↔
      ∃ k : T.QuantaWaveNumber, E = (T.energyEigenvalue k : ℂ) :=
  T.hasEigenvalue_hamiltonian_iff E

/-- Todo autovalor `E` del Hamiltoniano de amarre fuerte cae en la banda de radio `2 |t|`
centrada en `E₀`. -/
theorem tightBinding_eigenvalue_band (T : TightBindingChain) {E : ℂ}
    (hE : Module.End.HasEigenvalue T.hamiltonian E) :
    ‖E - (T.E0 : ℂ)‖ ≤ 2 * |T.t| := by
  obtain ⟨k, rfl⟩ := (T.hasEigenvalue_hamiltonian_iff E).mp hE
  have hsub : (T.energyEigenvalue k : ℂ) - (T.E0 : ℂ) =
      ((-(2 * T.t * Real.cos ((k : ℝ) * T.a)) : ℝ) : ℂ) := by
    unfold TightBindingChain.energyEigenvalue
    push_cast
    ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcos : |Real.cos ((k : ℝ) * T.a)| ≤ 1 := Real.abs_cos_le_one _
  have ht : 0 ≤ 2 * |T.t| := by positivity
  nlinarith

/-! ## 2. Sector fermiónico quiral / Yukawa escalonado -/

/-- Forma de anticonmutador `{S, K} = 0` entre el operador de subred `S` y el *hopping* `K`
para `N` par. -/
theorem sublatticeOp_anticomm_hoppingOp (T : TightBindingChain) (hN : Even T.N) :
    SquatterManUnifiedChain.sublatticeOp T ∘ₗ SquatterManUnifiedChain.hoppingOp T +
      SquatterManUnifiedChain.hoppingOp T ∘ₗ SquatterManUnifiedChain.sublatticeOp T = 0 := by
  rw [SquatterManUnifiedChain.sublatticeOp_comp_hoppingOp T hN]
  exact neg_add_cancel _

/-- Resumen completo del sector Yukawa escalonado para `4 ∣ N`:
recuperación libre en `v = 0`, hermiticidad, `S² = id`, `{S, K} = 0`, cota espectral `|y v|`,
existencia explícita del par electrón/positrón en `E₀ ± y v` y brecha exacta `2 |y v|`. -/
theorem yukawa_staggered_exact_gap (T : TightBindingChain) (h4 : 4 ∣ T.N) (y v : ℝ) :
    let H := SquatterManUnifiedChain.yukawaHamiltonian T y v
    let S := SquatterManUnifiedChain.sublatticeOp T
    let K := SquatterManUnifiedChain.hoppingOp T
    let m := SquatterManUnifiedChain.yukawaMass y v
    SquatterManUnifiedChain.yukawaHamiltonian T y 0 = T.hamiltonian ∧
    (∀ ψ φ : T.HilbertSpace, ⟪H ψ, φ⟫_ℂ = ⟪ψ, H φ⟫_ℂ) ∧
    S ∘ₗ S = LinearMap.id ∧
    S ∘ₗ K + K ∘ₗ S = 0 ∧
    (∀ (E : ℂ) (ψ : T.HilbertSpace), ψ ≠ 0 → H ψ = E • ψ → m ≤ ‖E - (T.E0 : ℂ)‖) ∧
    (SquatterManUnifiedChain.electronState T ≠ 0 ∧
      H (SquatterManUnifiedChain.electronState T) =
        ((T.E0 + y * v : ℝ) : ℂ) • SquatterManUnifiedChain.electronState T) ∧
    (SquatterManUnifiedChain.positronState T ≠ 0 ∧
      H (SquatterManUnifiedChain.positronState T) =
        ((T.E0 - y * v : ℝ) : ℂ) • SquatterManUnifiedChain.positronState T) ∧
    ‖((T.E0 + y * v : ℝ) : ℂ) - ((T.E0 - y * v : ℝ) : ℂ)‖ = 2 * m := by
  have hN : Even T.N := by
    obtain ⟨k, hk⟩ := h4
    exact ⟨2 * k, by omega⟩
  refine ⟨SquatterManUnifiedChain.yukawaHamiltonian_vev_zero T y,
    SquatterManUnifiedChain.yukawaHamiltonian_hermitian T y v,
    SquatterManUnifiedChain.sublatticeOp_comp_self T,
    sublatticeOp_anticomm_hoppingOp T hN,
    fun _ _ hψ hE => SquatterManUnifiedChain.yukawaMass_le_norm_eigenvalue_sub T hN y v hψ hE,
    ⟨SquatterManUnifiedChain.bandEdgeState_ne_zero T,
      SquatterManUnifiedChain.yukawaHamiltonian_electronState T h4 y v⟩,
    ⟨SquatterManUnifiedChain.positronState_ne_zero T h4,
      SquatterManUnifiedChain.yukawaHamiltonian_positronState T h4 y v⟩,
    SquatterManUnifiedChain.electron_positron_gap_width T y v⟩

/-! ## 3. Sector gauge Kogut–Susskind y ley de área de Wilson -/

section GaugeQuantization

variable {ι δ G : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
  [Group G] [Fintype G] [DecidableEq G]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elecProj_smul (μ : δ) (p : ι) (c : ℂ) (ψ : State ι δ G) :
    elecProj μ p (c • ψ) = c • elecProj μ p ψ := by
  funext U
  simp only [elecProj, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elec_smul (μ : δ) (p : ι) (c : ℂ) (ψ : State ι δ G) :
    elec μ p (c • ψ) = c • elec μ p ψ := by
  funext U
  have h := congrFun (elecProj_smul μ p c ψ) U
  simp only [elec, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h]
  ring

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elecProj_add (μ : δ) (p : ι) (a b : State ι δ G) :
    elecProj μ p (a + b) = elecProj μ p a + elecProj μ p b := by
  funext U
  simp only [elecProj, Pi.add_apply, Finset.sum_add_distrib, mul_add]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elec_add (μ : δ) (p : ι) (a b : State ι δ G) :
    elec μ p (a + b) = elec μ p a + elec μ p b := by
  funext U
  have h := congrFun (elecProj_add μ p a b) U
  simp only [elec, Pi.add_apply] at h ⊢
  rw [h]
  ring

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
/-- Los proyectores eléctricos `P_{μ,p}` y `P_{ν,q}` conmutan entre sí. -/
theorem elecProj_comm (μ ν : δ) (p q : ι) (ψ : State ι δ G) :
    elecProj μ p (elecProj ν q ψ) = elecProj ν q (elecProj μ p ψ) := by
  by_cases hne : (μ, p) = (ν, q)
  · cases hne
    rfl
  · funext U
    simp only [elecProj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
    rw [KogutSusskindGap.shift_comm (Ne.symm hne) k h U]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
/-- Cada término eléctrico `1 - P_{μ,p}` es idempotente. -/
theorem elec_idem (μ : δ) (p : ι) (ψ : State ι δ G) :
    elec μ p (elec μ p ψ) = elec μ p ψ := by
  funext U
  have hsub := congrFun (KogutSusskindGap.elecProj_sub μ p ψ (elecProj μ p ψ)) U
  have hi := congrFun (elecProj_idem μ p ψ) U
  change (ψ U - elecProj μ p ψ U) - elecProj μ p (fun V => ψ V - elecProj μ p ψ V) U =
    ψ U - elecProj μ p ψ U
  rw [hsub, hi, sub_self, sub_zero]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
/-- Los operadores eléctricos `1 - P_{μ,p}` y `1 - P_{ν,q}` conmutan entre sí. -/
theorem elec_comm (μ ν : δ) (p q : ι) (ψ : State ι δ G) :
    elec μ p (elec ν q ψ) = elec ν q (elec μ p ψ) := by
  funext U
  have h1 := congrFun (KogutSusskindGap.elecProj_sub μ p ψ (elecProj ν q ψ)) U
  have h2 := congrFun (KogutSusskindGap.elecProj_sub ν q ψ (elecProj μ p ψ)) U
  have hc := congrFun (elecProj_comm μ ν p q ψ) U
  change (ψ U - elecProj ν q ψ U) - elecProj μ p (fun V => ψ V - elecProj ν q ψ V) U =
    (ψ U - elecProj μ p ψ U) - elecProj ν q (fun V => ψ V - elecProj μ p ψ V) U
  rw [h1, h2, hc]
  ring

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elecProj_elec_eq_zero (μ : δ) (p : ι) (ψ : State ι δ G) :
    elecProj μ p (elec μ p ψ) = 0 := by
  funext U
  have hsub := congrFun (KogutSusskindGap.elecProj_sub μ p ψ (elecProj μ p ψ)) U
  have hi := congrFun (elecProj_idem μ p ψ) U
  change elecProj μ p (fun V => ψ V - elecProj μ p ψ V) U = 0
  rw [hsub, hi, sub_self]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elec_comm_elecProj (μ ν : δ) (p q : ι) (ψ : State ι δ G) :
    elec μ p (elecProj ν q ψ) = elecProj ν q (elec μ p ψ) := by
  funext U
  have hsub := congrFun (KogutSusskindGap.elecProj_sub ν q ψ (elecProj μ p ψ)) U
  have hc := congrFun (elecProj_comm μ ν p q ψ) U
  change elecProj ν q ψ U - elecProj μ p (elecProj ν q ψ) U =
    elecProj ν q (fun V => ψ V - elecProj μ p ψ V) U
  rw [hsub, hc]

/-- Suma de los operadores eléctricos `1 - P_e` sobre un conjunto finito `S` de enlaces. -/
def elecSet (S : Finset (δ × ι)) (ψ : State ι δ G) : State ι δ G :=
  fun U => ∑ e ∈ S, elec e.1 e.2 ψ U

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elecSet_empty (ψ : State ι δ G) : elecSet (∅ : Finset (δ × ι)) ψ = 0 := by
  funext U
  simp [elecSet]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elecSet_insert {e₀ : δ × ι} {S : Finset (δ × ι)} (he₀ : e₀ ∉ S) (ψ : State ι δ G) :
    elecSet (insert e₀ S) ψ = elec e₀.1 e₀.2 ψ + elecSet S ψ := by
  funext U
  simp [elecSet, Finset.sum_insert he₀]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elecSet_comm_elec (S : Finset (δ × ι)) (μ : δ) (p : ι) (ψ : State ι δ G) :
    elecSet S (elec μ p ψ) = elec μ p (elecSet S ψ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [elecSet_empty, elecSet_empty]
    funext U
    simp [elec, elecProj]
  | insert e₀ S he₀ ih =>
    rw [elecSet_insert he₀, elecSet_insert he₀, elec_add, elec_comm, ih]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
theorem elecSet_comm_elecProj (S : Finset (δ × ι)) (μ : δ) (p : ι) (ψ : State ι δ G) :
    elecSet S (elecProj μ p ψ) = elecProj μ p (elecSet S ψ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [elecSet_empty, elecSet_empty]
    funext U
    simp [elecProj]
  | insert e₀ S he₀ ih =>
    rw [elecSet_insert he₀, elecSet_insert he₀, elecProj_add, elec_comm_elecProj, ih]

omit [DecidableEq G] in
theorem elecSet_univ (ψ : State ι δ G) : elecSet Finset.univ ψ = elecTotal ψ := by
  funext U
  simp only [elecSet, elecTotal, Fintype.sum_prod_type]

omit [Fintype ι] [Fintype δ] [DecidableEq G] in
/-- **Cuantización entera por inducción**: todo autovalor de `∑_{e ∈ S} (1 - P_e)` es un
entero natural `k ≤ |S|`. -/
theorem elecSet_eigenvalue_nat (S : Finset (δ × ι)) :
    ∀ {lam : ℂ} {ψ : State ι δ G}, ψ ≠ 0 → elecSet S ψ = lam • ψ →
      ∃ k : ℕ, k ≤ S.card ∧ lam = (k : ℂ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro lam ψ hψ heig
    rw [elecSet_empty] at heig
    have hlam : lam = 0 := by
      by_contra hne
      apply hψ
      funext U
      have hU := congrFun heig U
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hU
      exact (mul_eq_zero.mp hU.symm).resolve_left hne
    exact ⟨0, le_rfl, by simp [hlam]⟩
  | @insert e₀ S' he₀ ih =>
    intro lam ψ hψ heig
    set ψ₁ : State ι δ G := elec e₀.1 e₀.2 ψ
    set ψ₀ : State ι δ G := elecProj e₀.1 e₀.2 ψ
    have hdecomp : ψ₁ + ψ₀ = ψ := by
      funext U
      simp only [ψ₁, ψ₀, elec, Pi.add_apply]
      ring
    have hor : ψ₁ ≠ 0 ∨ ψ₀ ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hψ
      rw [← hdecomp, hnot.1, hnot.2, add_zero]
    rw [elecSet_insert he₀] at heig
    rcases hor with h₁ | h₀
    · have heig₁ : elecSet S' ψ₁ = (lam - 1) • ψ₁ := by
        calc elecSet S' ψ₁
            = elec e₀.1 e₀.2 (elecSet S' ψ) := elecSet_comm_elec S' e₀.1 e₀.2 ψ
          _ = elec e₀.1 e₀.2 (lam • ψ - ψ₁) := by
              congr 1
              exact eq_sub_of_add_eq' heig
          _ = elec e₀.1 e₀.2 (lam • ψ) - elec e₀.1 e₀.2 ψ₁ := by
              funext U
              have hsub : elec e₀.1 e₀.2 (lam • ψ - ψ₁) =
                  elec e₀.1 e₀.2 (lam • ψ) + elec e₀.1 e₀.2 ((-1 : ℂ) • ψ₁) := by
                have := elec_add e₀.1 e₀.2 (lam • ψ) ((-1 : ℂ) • ψ₁)
                have hneg : lam • ψ - ψ₁ = lam • ψ + (-1 : ℂ) • ψ₁ := by
                  funext V; simp; ring
                rw [hneg, this]
              have hsm := elec_smul e₀.1 e₀.2 (-1 : ℂ) ψ₁
              have hval := congrFun hsub U
              rw [hsm] at hval
              simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hval ⊢
              linear_combination hval
          _ = lam • ψ₁ - ψ₁ := by
              rw [elec_smul, elec_idem]
          _ = (lam - 1) • ψ₁ := by
              funext U; simp [sub_mul]
      obtain ⟨k', hk', hlam'⟩ := ih h₁ heig₁
      refine ⟨k' + 1, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem he₀]; omega
      · push_cast; linear_combination hlam'
    · have heig₀ : elecSet S' ψ₀ = lam • ψ₀ := by
        calc elecSet S' ψ₀
            = elecProj e₀.1 e₀.2 (elecSet S' ψ) := elecSet_comm_elecProj S' e₀.1 e₀.2 ψ
          _ = elecProj e₀.1 e₀.2 (lam • ψ - ψ₁) := by
              congr 1
              exact eq_sub_of_add_eq' heig
          _ = elecProj e₀.1 e₀.2 (lam • ψ) - elecProj e₀.1 e₀.2 ψ₁ := by
              funext U
              have hsub := congrFun (KogutSusskindGap.elecProj_sub e₀.1 e₀.2 (lam • ψ) ψ₁) U
              exact hsub
          _ = lam • ψ₀ := by
              rw [elecProj_smul, elecProj_elec_eq_zero, sub_zero]
      obtain ⟨k', hk', hlam'⟩ := ih h₀ heig₀
      refine ⟨k', ?_, hlam'⟩
      rw [Finset.card_insert_of_notMem he₀]
      omega

omit [DecidableEq G] in
/-- **Cuantización entera de `elecTotal`**: todo autovalor del operador eléctrico total es un
entero natural `k ≤ |δ × ι|`. -/
theorem elecTotal_eigenvalue_nat {lam : ℂ} {ψ : State ι δ G}
    (hψ : ψ ≠ 0) (heig : elecTotal ψ = lam • ψ) :
    ∃ k : ℕ, k ≤ Fintype.card (δ × ι) ∧ lam = (k : ℂ) := by
  have heig' : elecSet (Finset.univ : Finset (δ × ι)) ψ = lam • ψ := by
    rw [elecSet_univ, heig]
  simpa [Finset.card_univ] using elecSet_eigenvalue_nat Finset.univ hψ heig'

omit [Group G] [DecidableEq G] in
theorem nsq_pos_of_ne_zero {ψ : State ι δ G} (hψ : ψ ≠ 0) : 0 < nsq ψ := by
  have hne : ∃ U : Conf ι δ G, ψ U ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hψ (funext hall)
  obtain ⟨U₀, hU₀⟩ := hne
  have hpos : 0 < ‖ψ U₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hU₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun U _ => sq_nonneg ‖ψ U‖) (Finset.mem_univ U₀))

omit [DecidableEq G] in
/-- **Autovalores eléctricos estrictamente positivos**: sobre estados no nulos ortogonales a las
constantes (`∑ U, ψ U = 0`), todo autovalor de `elecTotal` es un entero natural `1 ≤ k ≤ |δ × ι|`. -/
theorem elecTotal_eigenvalue_nat_ge_one {lam : ℂ} {ψ : State ι δ G}
    (hψ : ψ ≠ 0) (h0 : ∑ U, ψ U = 0) (heig : elecTotal ψ = lam • ψ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card (δ × ι) ∧ lam = (k : ℂ) := by
  obtain ⟨k, hk_le, rfl⟩ := elecTotal_eigenvalue_nat hψ heig
  have hgap := KogutSusskindGap.gap_elec ψ h0
  rw [heig] at hgap
  have hip : ip ψ ((k : ℂ) • ψ) = (((k : ℝ) * nsq ψ : ℝ) : ℂ) := by
    calc ip ψ ((k : ℂ) • ψ)
        = (k : ℂ) * ip ψ ψ := by
          unfold ip
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      _ = (k : ℂ) * (nsq ψ : ℂ) := by rw [ip_self]
      _ = (((k : ℝ) * nsq ψ : ℝ) : ℂ) := by push_cast; rfl
  rw [hip, Complex.ofReal_re] at hgap
  have hpos : 0 < nsq ψ := nsq_pos_of_ne_zero hψ
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
  have hk_ge : 1 ≤ k := by exact_mod_cast hk_real
  exact ⟨k, hk_ge, hk_le, rfl⟩

omit [DecidableEq G] in
/-- **Resumen del sector Kogut–Susskind y ley de área de Wilson**: simetría, no negatividad,
ley de Gauss, cuantización entera `≥ 1`, brecha espectral finita `lE - lB * 2n * |R| > 0`,
tensión de cuerda positiva `σ = log(t'/t)` y brecha glueball `σ * R_loop > 0`. -/
theorem kogutSusskind_wilson_sector {n m : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ))
    {lE lB t_w t_w' : ℝ} {R_loop : ℕ}
    (hE : 0 ≤ lE) (hB : 0 ≤ lB) (hsmall : lB * (2 * (n : ℝ) * (R.card : ℝ)) < lE)
    (hm : Module.finrank ℂ (EH ι δ G) = m)
    (htw : 0 < t_w) (htw' : t_w < t_w') (hRloop : 0 < R_loop) :
    (∀ φ ψ : State ι δ G, ip φ (ham ρ τ R lE lB ψ) = ip (ham ρ τ R lE lB φ) ψ) ∧
    (∀ ψ : State ι δ G, 0 ≤ (ip ψ (ham ρ τ R lE lB ψ)).re) ∧
    (∀ (g : ι → G) (ψ : State ι δ G),
      (∀ r ∈ R, τ r.2.2 (τ r.2.1 r.1) = τ r.2.1 (τ r.2.2 r.1)) →
      ham ρ τ R lE lB (gaugeState τ g ψ) = gaugeState τ g (ham ρ τ R lE lB ψ)) ∧
    (HE ρ τ R lE lB).IsSymmetric ∧
    (∃ i0 : Fin m,
      (HE_isSymmetric (ρ := ρ) (τ := τ) (R := R) (lE := lE) (lB := lB)).eigenvalues hm i0
        ≤ lB * (2 * (n : ℝ) * (R.card : ℝ)) ∧
      ∀ i, i ≠ i0 →
        lE ≤ (HE_isSymmetric (ρ := ρ) (τ := τ) (R := R) (lE := lE) (lB := lB)).eigenvalues hm i) ∧
    (∀ {lam : ℂ} {ψ : State ι δ G}, ψ ≠ 0 → ∑ U, ψ U = 0 → elecTotal ψ = lam • ψ →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card (δ × ι) ∧ lam = (k : ℂ)) ∧
    0 < KogutSusskindBridge.stringTension t_w t_w' ∧
    0 < KogutSusskindBridge.glueballGap (KogutSusskindBridge.stringTension t_w t_w') R_loop := by
  have hσ := KogutSusskindBridge.stringTension_pos htw htw'
  exact ⟨ham_symm ρ τ R lE lB,
    ham_nonneg ρ τ R hE hB,
    fun g ψ hcomm => ham_gauge τ ρ R lE lB g ψ hcomm,
    HE_isSymmetric,
    spectral_gap hE hB hsmall hm,
    fun hψ h0 heig => elecTotal_eigenvalue_nat_ge_one hψ h0 heig,
    hσ,
    KogutSusskindBridge.glueballGap_pos hσ hRloop⟩

end GaugeQuantization

/-! ## 4. Costura dinámica: Peierls `U(1)` + Yukawa escalonado + Kogut–Susskind -/

/-! ### 4.1 Operador fermiónico de Peierls–Yukawa en `T.HilbertSpace` -/

/-- *Hopping* de Peierls acoplado a enlaces complejos `u : Fin T.N → ℂ`:
`-t ∑ n, (u n |n⟩⟨n+1| + conj(u n) |n+1⟩⟨n|)`. -/
def peierlsHoppingOp (T : TightBindingChain) (u : Fin T.N → ℂ) :
    T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  -(T.t : ℂ) • ∑ n : Fin T.N, (u n • |n⟩⟨n + 1| + conj (u n) • |n + 1⟩⟨n|)

/-- Hamiltoniano de Dirac/Yukawa escalonado con enlaces de Peierls `u` y masa escalonada `m`. -/
def peierlsStaggeredHamiltonian (T : TightBindingChain) (u : Fin T.N → ℂ) (m : ℝ) :
    T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  (T.E0 : ℂ) • LinearMap.id + peierlsHoppingOp T u + (m : ℂ) • SquatterManUnifiedChain.sublatticeOp T

/-- Hamiltoniano de Peierls–Yukawa con acoplamiento `y` y VEV `v`. -/
def peierlsYukawaHamiltonian (T : TightBindingChain) (u : Fin T.N → ℂ) (y v : ℝ) :
    T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  peierlsStaggeredHamiltonian T u (y * v)

lemma peierlsHoppingOp_apply_localizedState (T : TightBindingChain) (u : Fin T.N → ℂ)
    (n : Fin T.N) :
    peierlsHoppingOp T u |n⟩ =
      -(T.t : ℂ) • (u (n - 1) • |n - 1⟩ + conj (u n) • |n + 1⟩) := by
  simp only [peierlsHoppingOp, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.add_apply, localizedComp_apply_localizedState, smul_ite, smul_zero,
    Finset.sum_add_distrib]
  have h1 : ∑ x : Fin T.N, (if x + 1 = n then u x • (|x⟩ : T.HilbertSpace) else 0) =
      u (n - 1) • |n - 1⟩ := by
    have : ∀ x : Fin T.N, x + 1 = n ↔ x = n - 1 := fun x =>
      ⟨fun h => by rw [← h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ x : Fin T.N, (if x = n then conj (u x) • (|x + 1⟩ : T.HilbertSpace) else 0) =
      conj (u n) • |n + 1⟩ := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h1, h2]

/-- Con enlaces triviales `u ≡ 1`, `peierlsHoppingOp` coincide exactamente con `hoppingOp`. -/
theorem peierlsHoppingOp_trivial (T : TightBindingChain) :
    peierlsHoppingOp T (fun _ => (1 : ℂ)) = SquatterManUnifiedChain.hoppingOp T := by
  refine (localizedState (T := T)).toBasis.ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, peierlsHoppingOp_apply_localizedState,
    SquatterManUnifiedChain.hoppingOp_apply_localizedState, map_one, one_smul, add_comm]

/-- Con enlaces triviales `u ≡ 1`, se recupera exactamente `staggeredHamiltonian`. -/
theorem peierlsStaggeredHamiltonian_trivial (T : TightBindingChain) (m : ℝ) :
    peierlsStaggeredHamiltonian T (fun _ => (1 : ℂ)) m =
      SquatterManUnifiedChain.staggeredHamiltonian T m := by
  rw [peierlsStaggeredHamiltonian, peierlsHoppingOp_trivial,
    SquatterManUnifiedChain.staggeredHamiltonian, SquatterManUnifiedChain.hoppingOp]
  ext ψ
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  abel_nf

/-- Con enlaces triviales y `v = 0`, se recupera exactamente `T.hamiltonian` de Physlib. -/
theorem peierlsYukawaHamiltonian_free_limit (T : TightBindingChain) (y : ℝ) :
    peierlsYukawaHamiltonian T (fun _ => (1 : ℂ)) y 0 = T.hamiltonian := by
  rw [peierlsYukawaHamiltonian, mul_zero, peierlsStaggeredHamiltonian_trivial,
    SquatterManUnifiedChain.staggeredHamiltonian_zero]

/-- `peierlsHoppingOp` es hermítico para cualquier configuración de enlaces `u : Fin T.N → ℂ`. -/
theorem peierlsHoppingOp_hermitian (T : TightBindingChain) (u : Fin T.N → ℂ)
    (ψ φ : T.HilbertSpace) :
    ⟪peierlsHoppingOp T u ψ, φ⟫_ℂ = ⟪ψ, peierlsHoppingOp T u φ⟫_ℂ := by
  simp only [peierlsHoppingOp, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.add_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    inner_add_left, inner_add_right, localizedComp_adjoint, map_neg, Complex.conj_ofReal,
    starRingEnd_self_apply]
  congr 1
  exact Finset.sum_congr rfl fun n _ => add_comm _ _

/-- `peierlsStaggeredHamiltonian` es hermítico para cualquier enlace `u` y masa real `m`. -/
theorem peierlsStaggeredHamiltonian_hermitian (T : TightBindingChain) (u : Fin T.N → ℂ) (m : ℝ)
    (ψ φ : T.HilbertSpace) :
    ⟪peierlsStaggeredHamiltonian T u m ψ, φ⟫_ℂ = ⟪ψ, peierlsStaggeredHamiltonian T u m φ⟫_ℂ := by
  simp only [peierlsStaggeredHamiltonian, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, peierlsHoppingOp_hermitian, SquatterManUnifiedChain.sublatticeOp_hermitian]

/-- **Anticonmutación robusta ante gauge**: para `N` par y **cualquier** campo de enlaces `u`,
`{S, K_u} = 0`. -/
theorem sublatticeOp_comp_peierlsHoppingOp (T : TightBindingChain) (hN : Even T.N)
    (u : Fin T.N → ℂ) :
    SquatterManUnifiedChain.sublatticeOp T ∘ₗ peierlsHoppingOp T u =
      -(peierlsHoppingOp T u ∘ₗ SquatterManUnifiedChain.sublatticeOp T) := by
  refine (localizedState (T := T)).toBasis.ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.neg_apply,
    SquatterManUnifiedChain.sublatticeOp_apply_localizedState,
    peierlsHoppingOp_apply_localizedState, map_smul, map_add,
    SquatterManUnifiedChain.sublatticeSign_add_one T hN,
    SquatterManUnifiedChain.sublatticeSign_sub_one T hN]
  module

lemma re_inner_sublatticeOp_peierlsHoppingOp (T : TightBindingChain) (hN : Even T.N)
    (u : Fin T.N → ℂ) (ψ : T.HilbertSpace) :
    (⟪SquatterManUnifiedChain.sublatticeOp T ψ, peierlsHoppingOp T u ψ⟫_ℂ).re = 0 := by
  have h : ⟪SquatterManUnifiedChain.sublatticeOp T ψ, peierlsHoppingOp T u ψ⟫_ℂ =
      -conj ⟪SquatterManUnifiedChain.sublatticeOp T ψ, peierlsHoppingOp T u ψ⟫_ℂ := by
    calc ⟪SquatterManUnifiedChain.sublatticeOp T ψ, peierlsHoppingOp T u ψ⟫_ℂ
        = ⟪ψ, (SquatterManUnifiedChain.sublatticeOp T ∘ₗ peierlsHoppingOp T u) ψ⟫_ℂ := by
          rw [SquatterManUnifiedChain.sublatticeOp_hermitian, LinearMap.comp_apply]
      _ = -⟪ψ, peierlsHoppingOp T u (SquatterManUnifiedChain.sublatticeOp T ψ)⟫_ℂ := by
          rw [sublatticeOp_comp_peierlsHoppingOp T hN u, LinearMap.neg_apply, LinearMap.comp_apply,
            inner_neg_right]
      _ = -⟪peierlsHoppingOp T u ψ, SquatterManUnifiedChain.sublatticeOp T ψ⟫_ℂ := by
          rw [peierlsHoppingOp_hermitian]
      _ = -conj ⟪SquatterManUnifiedChain.sublatticeOp T ψ, peierlsHoppingOp T u ψ⟫_ℂ := by
          rw [inner_conj_symm]
  have h2 := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at h2
  linarith

/-- Identidad pitagórica de Peierls–Yukawa:
`‖(H_{u,m} - E₀) ψ‖² = m² ‖ψ‖² + ‖K_u ψ‖²` para `N` par y cualquier `u`. -/
theorem peierls_norm_sq_identity (T : TightBindingChain) (hN : Even T.N)
    (u : Fin T.N → ℂ) (m : ℝ) (ψ : T.HilbertSpace) :
    ‖peierlsStaggeredHamiltonian T u m ψ - (T.E0 : ℂ) • ψ‖ ^ 2 =
      m ^ 2 * ‖ψ‖ ^ 2 + ‖peierlsHoppingOp T u ψ‖ ^ 2 := by
  have hsub : peierlsStaggeredHamiltonian T u m ψ - (T.E0 : ℂ) • ψ =
      (m : ℂ) • SquatterManUnifiedChain.sublatticeOp T ψ + peierlsHoppingOp T u ψ := by
    simp only [peierlsStaggeredHamiltonian, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    abel
  rw [hsub]
  have hsq := @norm_add_sq ℂ _ _ _ _ ((m : ℂ) • SquatterManUnifiedChain.sublatticeOp T ψ)
    (peierlsHoppingOp T u ψ)
  have hre : RCLike.re ((m : ℂ) *
      ⟪SquatterManUnifiedChain.sublatticeOp T ψ, peierlsHoppingOp T u ψ⟫_ℂ) = 0 := by
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul,
      re_inner_sublatticeOp_peierlsHoppingOp T hN u, mul_zero]
  rw [inner_smul_left, Complex.conj_ofReal, hre, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, SquatterManUnifiedChain.norm_sublatticeOp] at hsq
  have hm2 : |m| ^ 2 = m ^ 2 := sq_abs m
  nlinarith only [hsq, hm2]

/-- **Cota de masa invariante ante enlaces de Peierls**: `|m| ‖ψ‖ ≤ ‖(H_{u,m} - E₀) ψ‖`. -/
theorem peierls_mass_mul_norm_le (T : TightBindingChain) (hN : Even T.N)
    (u : Fin T.N → ℂ) (m : ℝ) (ψ : T.HilbertSpace) :
    |m| * ‖ψ‖ ≤ ‖peierlsStaggeredHamiltonian T u m ψ - (T.E0 : ℂ) • ψ‖ := by
  have hsq := peierls_norm_sq_identity T hN u m ψ
  have h0 : 0 ≤ |m| * ‖ψ‖ := mul_nonneg (abs_nonneg m) (norm_nonneg ψ)
  have h1 : 0 ≤ ‖peierlsStaggeredHamiltonian T u m ψ - (T.E0 : ℂ) • ψ‖ := norm_nonneg _
  have hm2 : (|m| * ‖ψ‖) ^ 2 = m ^ 2 * ‖ψ‖ ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg ‖peierlsHoppingOp T u ψ‖]

/-- **Gap espectral de Peierls–Yukawa**: para `N` par y cualquier campo de enlaces `u`,
todo autovalor `E` de `peierlsYukawaHamiltonian T u y v` cumple `|y v| ≤ ‖E - E₀‖`. -/
theorem peierls_mass_le_norm_eigenvalue_sub (T : TightBindingChain) (hN : Even T.N)
    (u : Fin T.N → ℂ) (y v : ℝ) {E : ℂ} {ψ : T.HilbertSpace}
    (hψ : ψ ≠ 0) (hE : peierlsYukawaHamiltonian T u y v ψ = E • ψ) :
    SquatterManUnifiedChain.yukawaMass y v ≤ ‖E - (T.E0 : ℂ)‖ := by
  have h := peierls_mass_mul_norm_le T hN u (y * v) ψ
  change |y * v| * ‖ψ‖ ≤ ‖peierlsYukawaHamiltonian T u y v ψ - (T.E0 : ℂ) • ψ‖ at h
  rw [hE, ← sub_smul, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hψ)

lemma inner_localizedState_eq_val (T : TightBindingChain) (n : Fin T.N) (ψ : T.HilbertSpace) :
    ⟪(|n⟩ : T.HilbertSpace), ψ⟫_ℂ = ψ.val.ofLp n := by
  change inner ℂ (QuantumMechanics.FiniteHilbertSpace.basisFun (Fin T.N) n) ψ = ψ.val.ofLp n
  rw [QuantumMechanics.FiniteHilbertSpace.inner_eq_val,
    QuantumMechanics.FiniteHilbertSpace.basisFun_apply]
  exact EuclideanSpace.inner_single_left n (1 : ℂ) ψ.val |>.trans (by simp)

/-- Coordenada puntual del *hopping* de Peierls. -/
theorem inner_localizedState_peierlsHoppingOp (T : TightBindingChain) (u : Fin T.N → ℂ)
    (n : Fin T.N) (ψ : T.HilbertSpace) :
    ⟪(|n⟩ : T.HilbertSpace), peierlsHoppingOp T u ψ⟫_ℂ =
      -(T.t : ℂ) * (u n * ⟪|n + 1⟩, ψ⟫_ℂ + conj (u (n - 1)) * ⟪|n - 1⟩, ψ⟫_ℂ) := by
  rw [← peierlsHoppingOp_hermitian, peierlsHoppingOp_apply_localizedState]
  simp only [inner_smul_left, inner_add_left, map_neg, Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

lemma norm_sq_hilbertSpace_eq_sum (T : TightBindingChain) (ψ : T.HilbertSpace) :
    ‖ψ‖ ^ 2 = ∑ n : Fin T.N, ‖⟪(|n⟩ : T.HilbertSpace), ψ⟫_ℂ‖ ^ 2 := by
  simp only [inner_localizedState_eq_val]
  exact EuclideanSpace.norm_sq_eq ψ.val

/-- Cota de operador del *hopping* de Peierls cuando `‖u n‖ ≤ 1`:
`‖K_u ψ‖ ≤ 2 |t| ‖ψ‖`. -/
theorem norm_peierlsHoppingOp_le (T : TightBindingChain) {u : Fin T.N → ℂ}
    (hu : ∀ n, ‖u n‖ ≤ 1) (ψ : T.HilbertSpace) :
    ‖peierlsHoppingOp T u ψ‖ ≤ 2 * |T.t| * ‖ψ‖ := by
  have hsq : ‖peierlsHoppingOp T u ψ‖ ^ 2 ≤ (2 * |T.t| * ‖ψ‖) ^ 2 := by
    rw [norm_sq_hilbertSpace_eq_sum]
    calc ∑ n : Fin T.N, ‖⟪|n⟩, peierlsHoppingOp T u ψ⟫_ℂ‖ ^ 2
        = ∑ n : Fin T.N, |T.t| ^ 2 *
            ‖u n * ⟪|n + 1⟩, ψ⟫_ℂ + conj (u (n - 1)) * ⟪|n - 1⟩, ψ⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [inner_localizedState_peierlsHoppingOp, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, mul_pow]
      _ ≤ ∑ n : Fin T.N, |T.t| ^ 2 *
            (2 * ‖⟪|n + 1⟩, ψ⟫_ℂ‖ ^ 2 + 2 * ‖⟪|n - 1⟩, ψ⟫_ℂ‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have htri : ‖u n * ⟪|n + 1⟩, ψ⟫_ℂ + conj (u (n - 1)) * ⟪|n - 1⟩, ψ⟫_ℂ‖ ≤
              ‖⟪|n + 1⟩, ψ⟫_ℂ‖ + ‖⟪|n - 1⟩, ψ⟫_ℂ‖ := by
            calc _ ≤ ‖u n * ⟪|n + 1⟩, ψ⟫_ℂ‖ + ‖conj (u (n - 1)) * ⟪|n - 1⟩, ψ⟫_ℂ‖ :=
                  norm_add_le _ _
              _ = ‖u n‖ * ‖⟪|n + 1⟩, ψ⟫_ℂ‖ + ‖u (n - 1)‖ * ‖⟪|n - 1⟩, ψ⟫_ℂ‖ := by
                  simp
              _ ≤ 1 * ‖⟪|n + 1⟩, ψ⟫_ℂ‖ + 1 * ‖⟪|n - 1⟩, ψ⟫_ℂ‖ :=
                  add_le_add (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (hu (n - 1)) (norm_nonneg _))
              _ = _ := by ring
          have hcs : (‖⟪|n + 1⟩, ψ⟫_ℂ‖ + ‖⟪|n - 1⟩, ψ⟫_ℂ‖) ^ 2 ≤
              2 * ‖⟪|n + 1⟩, ψ⟫_ℂ‖ ^ 2 + 2 * ‖⟪|n - 1⟩, ψ⟫_ℂ‖ ^ 2 := by
            nlinarith [sq_nonneg (‖⟪|n + 1⟩, ψ⟫_ℂ‖ - ‖⟪|n - 1⟩, ψ⟫_ℂ‖)]
          nlinarith [norm_nonneg (u n * ⟪|n + 1⟩, ψ⟫_ℂ + conj (u (n - 1)) * ⟪|n - 1⟩, ψ⟫_ℂ)]
      _ = 2 * |T.t| ^ 2 * (∑ n : Fin T.N, ‖⟪|n + 1⟩, ψ⟫_ℂ‖ ^ 2 +
            ∑ n : Fin T.N, ‖⟪|n - 1⟩, ψ⟫_ℂ‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ = (2 * |T.t| * ‖ψ‖) ^ 2 := by
          have s1 : ∑ n : Fin T.N, ‖⟪|n + 1⟩, ψ⟫_ℂ‖ ^ 2 =
              ∑ n : Fin T.N, ‖⟪|n⟩, ψ⟫_ℂ‖ ^ 2 :=
            Equiv.sum_comp (Equiv.addRight (1 : Fin T.N)) (fun n => ‖⟪|n⟩, ψ⟫_ℂ‖ ^ 2)
          have s2 : ∑ n : Fin T.N, ‖⟪|n - 1⟩, ψ⟫_ℂ‖ ^ 2 =
              ∑ n : Fin T.N, ‖⟪|n⟩, ψ⟫_ℂ‖ ^ 2 :=
            Equiv.sum_comp (Equiv.subRight (1 : Fin T.N)) (fun n => ‖⟪|n⟩, ψ⟫_ℂ‖ ^ 2)
          rw [s1, s2, ← norm_sq_hilbertSpace_eq_sum]
          ring
  nlinarith [norm_nonneg (peierlsHoppingOp T u ψ),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * |T.t|) (norm_nonneg ψ)]

/-! ### 4.2 Enlaces de Peierls desde representaciones unitarias `U(1)` -/

section U1Links

variable {G : Type*} [Group G]

/-- Fase escalar extraída de una representación unitaria `ρ₁ : G →* U(1)`. -/
def u1Phase (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (g : G) : ℂ :=
  ((ρ₁ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0)

theorem u1Phase_one (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) : u1Phase ρ₁ 1 = 1 := by
  simp [u1Phase]

theorem u1Phase_mul (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (g h : G) :
    u1Phase ρ₁ (g * h) = u1Phase ρ₁ g * u1Phase ρ₁ h := by
  simp [u1Phase, Matrix.mul_apply]

theorem u1Phase_inv (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (g : G) :
    u1Phase ρ₁ g⁻¹ = conj (u1Phase ρ₁ g) := by
  simp [u1Phase, Matrix.star_apply]

theorem norm_u1Phase (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (g : G) :
    ‖u1Phase ρ₁ g‖ = 1 := by
  have h := Cell16GaugeWilson.sum_norm_sq_col (ρ₁ g) 0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  have h' : ‖u1Phase ρ₁ g‖ ^ 2 = 1 := h
  nlinarith [norm_nonneg (u1Phase ρ₁ g)]

theorem u1Phase_conj_mul (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (g : G) :
    conj (u1Phase ρ₁ g) * u1Phase ρ₁ g = 1 := by
  rw [← u1Phase_inv, ← u1Phase_mul, inv_mul_cancel, u1Phase_one]

/-- Enlace de Peierls sobre la cadena `T` inducido por los enlaces gauge `(μ₀, siteMap n)`. -/
def peierlsOfRep {ι δ : Type*} {T : TightBindingChain}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (μ₀ : δ) (siteMap : Fin T.N → ι)
    (U : Conf ι δ G) (n : Fin T.N) : ℂ :=
  u1Phase ρ₁ (U μ₀ (siteMap n))

theorem norm_peierlsOfRep {ι δ : Type*} {T : TightBindingChain}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (μ₀ : δ) (siteMap : Fin T.N → ι)
    (U : Conf ι δ G) (n : Fin T.N) :
    ‖peierlsOfRep ρ₁ μ₀ siteMap U n‖ = 1 :=
  norm_u1Phase ρ₁ _

theorem peierlsOfRep_one_conf {ι δ : Type*} {T : TightBindingChain}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (μ₀ : δ) (siteMap : Fin T.N → ι)
    (n : Fin T.N) :
    peierlsOfRep ρ₁ μ₀ siteMap (fun _ _ => 1) n = 1 :=
  u1Phase_one ρ₁

end U1Links

/-! ### 4.3 Espacio producto `CoupledSpace` y operadores dinámicos acoplados -/

section CoupledDynamics

variable {ι δ G : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
  [Group G] [Fintype G] [DecidableEq G]

/-- Espacio de Hilbert producto `EH(Conf ι δ G) ⊗ T.HilbertSpace`. -/
abbrev CoupledSpace (ι δ G : Type*) [Fintype ι] [Fintype δ] [Fintype G]
    (T : TightBindingChain) :=
  EuclideanSpace ℂ (Conf ι δ G × Fin T.N)

/-- Rebanada fermiónica fijando la configuración de enlaces `U`. -/
def fermionSlice {T : TightBindingChain} (Φ : CoupledSpace ι δ G T) (U : Conf ι δ G) :
    T.HilbertSpace :=
  ⟨WithLp.toLp 2 (fun n => Φ.ofLp (U, n))⟩

/-- Rebanada gauge fijando el sitio fermiónico `n`. -/
def gaugeSlice {T : TightBindingChain} (Φ : CoupledSpace ι δ G T) (n : Fin T.N) :
    State ι δ G :=
  fun U => Φ.ofLp (U, n)

/-- Estado producto `ψg ⊗ ψf`. -/
def tensorState {T : TightBindingChain} (ψg : EH ι δ G) (ψf : T.HilbertSpace) :
    CoupledSpace ι δ G T :=
  WithLp.toLp 2 (fun p => ψg.ofLp p.1 * ψf.val.ofLp p.2)

omit [Group G] [DecidableEq G] in
theorem inner_eq_sum_fermionSlice {T : TightBindingChain} (Φ Ψ : CoupledSpace ι δ G T) :
    inner ℂ Φ Ψ = ∑ U : Conf ι δ G, ⟪fermionSlice Φ U, fermionSlice Ψ U⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [QuantumMechanics.FiniteHilbertSpace.inner_eq_val, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

omit [Group G] [DecidableEq G] in
theorem inner_eq_sum_gaugeSlice {T : TightBindingChain} (Φ Ψ : CoupledSpace ι δ G T) :
    inner ℂ Φ Ψ = ∑ n : Fin T.N, ip (gaugeSlice Φ n) (gaugeSlice Ψ n) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, ip, gaugeSlice]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun U _ => mul_comm _ _

omit [Group G] [DecidableEq G] in
theorem norm_sq_eq_sum_fermionSlice {T : TightBindingChain} (Φ : CoupledSpace ι δ G T) :
    ‖Φ‖ ^ 2 = ∑ U : Conf ι δ G, ‖fermionSlice Φ U‖ ^ 2 := by
  have h : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = ∑ U : Conf ι δ G, ((‖fermionSlice Φ U‖ ^ 2 : ℝ) : ℂ) := by
    calc ((‖Φ‖ ^ 2 : ℝ) : ℂ)
        = inner ℂ Φ Φ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      _ = ∑ U : Conf ι δ G, ⟪fermionSlice Φ U, fermionSlice Φ U⟫_ℂ := inner_eq_sum_fermionSlice Φ Φ
      _ = ∑ U : Conf ι δ G, ((‖fermionSlice Φ U‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact_mod_cast h

omit [Group G] [DecidableEq G] in
theorem norm_sq_eq_sum_gaugeSlice {T : TightBindingChain} (Φ : CoupledSpace ι δ G T) :
    ‖Φ‖ ^ 2 = ∑ n : Fin T.N, nsq (gaugeSlice Φ n) := by
  have h : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = ∑ n : Fin T.N, (nsq (gaugeSlice Φ n) : ℂ) := by
    calc ((‖Φ‖ ^ 2 : ℝ) : ℂ)
        = inner ℂ Φ Φ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      _ = ∑ n : Fin T.N, ip (gaugeSlice Φ n) (gaugeSlice Φ n) := inner_eq_sum_gaugeSlice Φ Φ
      _ = ∑ n : Fin T.N, (nsq (gaugeSlice Φ n) : ℂ) := by
          refine Finset.sum_congr rfl fun n _ => ip_self _
  exact_mod_cast h

/-- Operador Kogut–Susskind levantado a `CoupledSpace`: `H_KS ⊗ id`. -/
def coupledGaugeOp {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ) (T : TightBindingChain) :
    CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T where
  toFun Φ := WithLp.toLp 2 (fun p => ham ρ τ R lE lB (gaugeSlice Φ p.2) p.1)
  map_add' Φ Ψ := by
    ext p
    have h := congrFun ((Hlin ρ τ R lE lB).map_add (gaugeSlice Φ p.2) (gaugeSlice Ψ p.2)) p.1
    exact h
  map_smul' c Φ := by
    ext p
    have h := congrFun ((Hlin ρ τ R lE lB).map_smul c (gaugeSlice Φ p.2)) p.1
    exact h

/-- Operador de materia Peierls–Yukawa acoplado dinámicamente a la configuración de enlaces `U`. -/
def coupledMatterOp (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) :
    CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T where
  toFun Φ := WithLp.toLp 2 (fun p =>
    (peierlsYukawaHamiltonian T (peierls p.1) y v (fermionSlice Φ p.1)).val.ofLp p.2)
  map_add' Φ Ψ := by
    ext p
    have hs : fermionSlice (Φ + Ψ) p.1 = fermionSlice Φ p.1 + fermionSlice Ψ p.1 := rfl
    change (peierlsYukawaHamiltonian T (peierls p.1) y v (fermionSlice (Φ + Ψ) p.1)).val.ofLp p.2 =
      (peierlsYukawaHamiltonian T (peierls p.1) y v (fermionSlice Φ p.1)).val.ofLp p.2 +
      (peierlsYukawaHamiltonian T (peierls p.1) y v (fermionSlice Ψ p.1)).val.ofLp p.2
    rw [hs, map_add]
    rfl
  map_smul' c Φ := by
    ext p
    have hs : fermionSlice (c • Φ) p.1 = c • fermionSlice Φ p.1 := rfl
    change (peierlsYukawaHamiltonian T (peierls p.1) y v (fermionSlice (c • Φ) p.1)).val.ofLp p.2 =
      c * (peierlsYukawaHamiltonian T (peierls p.1) y v (fermionSlice Φ p.1)).val.ofLp p.2
    rw [hs, map_smul]
    rfl

/-- **Hamiltoniano total acoplado**: `H_KS ⊗ id + H_{Peierls–Yukawa}[U]`. -/
def coupledHamiltonian {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) :
    CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T :=
  coupledGaugeOp ρ τ R lE lB T + coupledMatterOp T peierls y v

/-- **Operador acoplado de energía positiva**:
`H_KS ⊗ id + (H_{Peierls–Yukawa}[U] - E₀ id)²`. -/
def coupledEnergyOp {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) :
    CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T :=
  let D := coupledMatterOp T peierls y v - (T.E0 : ℂ) • LinearMap.id
  coupledGaugeOp ρ τ R lE lB T + D ∘ₗ D

omit [DecidableEq G] in
theorem coupledGaugeOp_isSymmetric {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ) (T : TightBindingChain) :
    (coupledGaugeOp ρ τ R lE lB T).IsSymmetric := by
  intro Φ Ψ
  rw [inner_eq_sum_gaugeSlice, inner_eq_sum_gaugeSlice]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (ham_symm ρ τ R lE lB (gaugeSlice Φ k) (gaugeSlice Ψ k)).symm

omit [Group G] [DecidableEq G] in
theorem coupledMatterOp_isSymmetric (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ)
    (y v : ℝ) :
    (coupledMatterOp T peierls y v).IsSymmetric := by
  intro Φ Ψ
  rw [inner_eq_sum_fermionSlice, inner_eq_sum_fermionSlice]
  refine Finset.sum_congr rfl fun U _ => ?_
  exact peierlsStaggeredHamiltonian_hermitian T (peierls U) (y * v)
    (fermionSlice Φ U) (fermionSlice Ψ U)

omit [DecidableEq G] in
/-- **Hermiticidad del Hamiltoniano total acoplado.** -/
theorem coupledHamiltonian_isSymmetric {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) :
    (coupledHamiltonian ρ τ R lE lB T peierls y v).IsSymmetric :=
  (coupledGaugeOp_isSymmetric ρ τ R lE lB T).add (coupledMatterOp_isSymmetric T peierls y v)

omit [DecidableEq G] in
/-- **Hermiticidad del operador acoplado de energía positiva.** -/
theorem coupledEnergyOp_isSymmetric {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) :
    (coupledEnergyOp ρ τ R lE lB T peierls y v).IsSymmetric := by
  set D : CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T :=
    coupledMatterOp T peierls y v - (T.E0 : ℂ) • LinearMap.id
  have hD : D.IsSymmetric := by
    intro Φ Ψ
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [coupledMatterOp_isSymmetric T peierls y v Φ Ψ]
  have hDD : (D ∘ₗ D).IsSymmetric := by
    intro Φ Ψ
    simp only [LinearMap.comp_apply]
    rw [hD (D Φ) Ψ, hD Φ (D Ψ)]
  exact (coupledGaugeOp_isSymmetric ρ τ R lE lB T).add hDD

omit [DecidableEq G] in
theorem coupledGaugeOp_tensorState {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (T : TightBindingChain) (ψg : EH ι δ G) (ψf : T.HilbertSpace) :
    coupledGaugeOp ρ τ R lE lB T (tensorState ψg ψf) =
      tensorState (HE ρ τ R lE lB ψg) ψf := by
  ext p
  have hs : gaugeSlice (tensorState ψg ψf) p.2 = (ψf.val.ofLp p.2) • ψg.ofLp := by
    funext U; simp [gaugeSlice, tensorState, mul_comm]
  change ham ρ τ R lE lB (gaugeSlice (tensorState ψg ψf) p.2) p.1 =
    ham ρ τ R lE lB ψg.ofLp p.1 * ψf.val.ofLp p.2
  rw [hs]
  have h := congrFun ((Hlin ρ τ R lE lB).map_smul (ψf.val.ofLp p.2) ψg.ofLp) p.1
  change ham ρ τ R lE lB ((ψf.val.ofLp p.2) • ψg.ofLp) p.1 =
    ψf.val.ofLp p.2 * ham ρ τ R lE lB ψg.ofLp p.1 at h
  rw [h, mul_comm]

omit [DecidableEq ι] [Group G] [DecidableEq G] in
theorem coupledMatterOp_free_tensorState (T : TightBindingChain) (y : ℝ)
    (ψg : EH ι δ G) (ψf : T.HilbertSpace) :
    coupledMatterOp T (fun _ _ => (1 : ℂ)) y 0 (tensorState ψg ψf) =
      tensorState ψg (T.hamiltonian ψf) := by
  ext p
  have hs : fermionSlice (tensorState ψg ψf) p.1 = (ψg.ofLp p.1) • ψf := by
    apply QuantumMechanics.FiniteHilbertSpace.ext
    ext k
    rfl
  change (peierlsYukawaHamiltonian T (fun _ => (1 : ℂ)) y 0
    (fermionSlice (tensorState ψg ψf) p.1)).val.ofLp p.2 =
    ψg.ofLp p.1 * (T.hamiltonian ψf).val.ofLp p.2
  rw [hs, peierlsYukawaHamiltonian_free_limit, map_smul]
  rfl

omit [DecidableEq G] in
/-- **Recuperación exacta del sector libre**: con `v = 0` y enlaces triviales `u ≡ 1`,
`coupledHamiltonian` se desacopla en `H_KS ⊗ id + id ⊗ T.hamiltonian`; y en el vacío eléctrico
(`ψg = one`, `lB = 0`) recupera exactamente `T.hamiltonian` con los autoestados `T.energyEigenstate k`
y autovalores `T.energyEigenvalue k = E₀ - 2 t cos(k a)`. -/
theorem coupledHamiltonian_free_limit {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (T : TightBindingChain) (y : ℝ) (ψg : EH ι δ G) (ψf : T.HilbertSpace) :
    coupledHamiltonian ρ τ R lE lB T (fun _ _ => (1 : ℂ)) y 0 (tensorState ψg ψf) =
      tensorState (HE ρ τ R lE lB ψg) ψf + tensorState ψg (T.hamiltonian ψf) ∧
    (let vac : EH ι δ G := WithLp.toLp 2 (one : State ι δ G)
     coupledHamiltonian ρ τ R lE 0 T (fun _ _ => (1 : ℂ)) y 0 (tensorState vac ψf) =
       tensorState vac (T.hamiltonian ψf) ∧
     ∀ k : T.QuantaWaveNumber,
       coupledHamiltonian ρ τ R lE 0 T (fun _ _ => (1 : ℂ)) y 0
         (tensorState vac (T.energyEigenstate k)) =
         (T.energyEigenvalue k : ℂ) • tensorState vac (T.energyEigenstate k)) := by
  have hgen : ∀ (a : EH ι δ G) (b : T.HilbertSpace) (lb : ℝ),
      coupledHamiltonian ρ τ R lE lb T (fun _ _ => (1 : ℂ)) y 0 (tensorState a b) =
        tensorState (HE ρ τ R lE lb a) b + tensorState a (T.hamiltonian b) := fun a b lb => by
    simp only [coupledHamiltonian, LinearMap.add_apply,
      coupledGaugeOp_tensorState, coupledMatterOp_free_tensorState]
  have hvac : HE ρ τ R lE 0 (WithLp.toLp 2 (one : State ι δ G)) = 0 := by
    ext U
    simp [HE, Hlin, ham, elecTotal_one]
  refine ⟨hgen ψg ψf lB, ?_, fun k => ?_⟩
  · rw [hgen, hvac]
    ext p
    simp [tensorState]
  · rw [hgen, hvac, T.hamiltonian_energyEigenstate k]
    ext p
    change (0 : ℂ) * _ + (one : State ι δ G) p.1 *
        ((T.energyEigenvalue k : ℂ) * (T.energyEigenstate k).val.ofLp p.2) =
      (T.energyEigenvalue k : ℂ) *
        ((one : State ι δ G) p.1 * (T.energyEigenstate k).val.ofLp p.2)
    ring

/-- Transformación gauge local simultánea sobre enlaces y fermiones acoplados. -/
def coupledGaugeAct (τ : δ → ι ≃ ι) (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ)
    {T : TightBindingChain} (siteMap : Fin T.N → ι) (g : ι → G)
    (Φ : CoupledSpace ι δ G T) : CoupledSpace ι δ G T :=
  WithLp.toLp 2 (fun p =>
    conj (u1Phase ρ₁ (g (siteMap p.2))) * Φ.ofLp (Cell16GaugeWilson.gaugeAct τ g p.1, p.2))

omit [DecidableEq G] in
theorem coupledGaugeOp_gauss {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) {T : TightBindingChain}
    (siteMap : Fin T.N → ι) (g : ι → G) (Φ : CoupledSpace ι δ G T)
    (hcomm : ∀ r ∈ R, τ r.2.2 (τ r.2.1 r.1) = τ r.2.1 (τ r.2.2 r.1)) :
    coupledGaugeOp ρ τ R lE lB T (coupledGaugeAct τ ρ₁ siteMap g Φ) =
      coupledGaugeAct τ ρ₁ siteMap g (coupledGaugeOp ρ τ R lE lB T Φ) := by
  ext p
  set c : ℂ := conj (u1Phase ρ₁ (g (siteMap p.2)))
  have hslice : gaugeSlice (coupledGaugeAct τ ρ₁ siteMap g Φ) p.2 =
      c • gaugeState τ g (gaugeSlice Φ p.2) := rfl
  change ham ρ τ R lE lB (gaugeSlice (coupledGaugeAct τ ρ₁ siteMap g Φ) p.2) p.1 =
    c * ham ρ τ R lE lB (gaugeSlice Φ p.2) (Cell16GaugeWilson.gaugeAct τ g p.1)
  rw [hslice]
  have hsm := congrFun ((Hlin ρ τ R lE lB).map_smul c (gaugeState τ g (gaugeSlice Φ p.2))) p.1
  change ham ρ τ R lE lB (c • gaugeState τ g (gaugeSlice Φ p.2)) p.1 =
    c * ham ρ τ R lE lB (gaugeState τ g (gaugeSlice Φ p.2)) p.1 at hsm
  rw [hsm, congrFun (ham_gauge τ ρ R lE lB g (gaugeSlice Φ p.2) hcomm) p.1]
  rfl

omit [DecidableEq ι] [DecidableEq δ] [DecidableEq G] in
theorem coupledMatterOp_gauss (τ : δ → ι ≃ ι)
    (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (μ₀ : δ)
    {T : TightBindingChain} (siteMap : Fin T.N → ι)
    (hstep : ∀ k : Fin T.N, τ μ₀ (siteMap k) = siteMap (k + 1))
    (y v : ℝ) (g : ι → G) (Φ : CoupledSpace ι δ G T) :
    coupledMatterOp T (peierlsOfRep ρ₁ μ₀ siteMap) y v (coupledGaugeAct τ ρ₁ siteMap g Φ) =
      coupledGaugeAct τ ρ₁ siteMap g (coupledMatterOp T (peierlsOfRep ρ₁ μ₀ siteMap) y v Φ) := by
  ext ⟨U, k⟩
  set U' : Conf ι δ G := Cell16GaugeWilson.gaugeAct τ g U
  have hcoord : ∀ (Ψ : CoupledSpace ι δ G T) (V : Conf ι δ G) (j : Fin T.N),
      (coupledMatterOp T (peierlsOfRep ρ₁ μ₀ siteMap) y v Ψ).ofLp (V, j) =
        ((T.E0 : ℂ) + ((y * v : ℝ) : ℂ) * SquatterManUnifiedChain.sublatticeSign T j) *
            Ψ.ofLp (V, j) +
          (-(T.t : ℂ)) * (peierlsOfRep ρ₁ μ₀ siteMap V j * Ψ.ofLp (V, j + 1) +
            conj (peierlsOfRep ρ₁ μ₀ siteMap V (j - 1)) * Ψ.ofLp (V, j - 1)) := by
    intro Ψ V j
    have hval : (peierlsYukawaHamiltonian T (peierlsOfRep ρ₁ μ₀ siteMap V) y v
        (fermionSlice Ψ V)).val.ofLp j =
        ⟪|j⟩, peierlsYukawaHamiltonian T (peierlsOfRep ρ₁ μ₀ siteMap V) y v
          (fermionSlice Ψ V)⟫_ℂ := (inner_localizedState_eq_val T j _).symm
    change (peierlsYukawaHamiltonian T (peierlsOfRep ρ₁ μ₀ siteMap V) y v
        (fermionSlice Ψ V)).val.ofLp j = _
    rw [hval, peierlsYukawaHamiltonian, peierlsStaggeredHamiltonian]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_right, inner_smul_right, inner_localizedState_peierlsHoppingOp]
    have hS : ⟪|j⟩, SquatterManUnifiedChain.sublatticeOp T (fermionSlice Ψ V)⟫_ℂ =
        SquatterManUnifiedChain.sublatticeSign T j * ⟪|j⟩, fermionSlice Ψ V⟫_ℂ := by
      rw [← SquatterManUnifiedChain.sublatticeOp_hermitian,
        SquatterManUnifiedChain.sublatticeOp_apply_localizedState,
        inner_smul_left, SquatterManUnifiedChain.conj_sublatticeSign]
    rw [hS]
    simp only [inner_localizedState_eq_val, fermionSlice]
    ring
  rw [hcoord, show (coupledGaugeAct τ ρ₁ siteMap g
      (coupledMatterOp T (peierlsOfRep ρ₁ μ₀ siteMap) y v Φ)).ofLp (U, k) =
      conj (u1Phase ρ₁ (g (siteMap k))) *
        (coupledMatterOp T (peierlsOfRep ρ₁ μ₀ siteMap) y v Φ).ofLp (U', k) from rfl,
    hcoord]
  have hf : peierlsOfRep ρ₁ μ₀ siteMap U' k =
      u1Phase ρ₁ (g (siteMap k)) * peierlsOfRep ρ₁ μ₀ siteMap U k *
        conj (u1Phase ρ₁ (g (siteMap (k + 1)))) := by
    simp only [peierlsOfRep, U', Cell16GaugeWilson.gaugeAct, hstep k,
      u1Phase_mul, u1Phase_inv]
  have hb : conj (peierlsOfRep ρ₁ μ₀ siteMap U' (k - 1)) =
      conj (u1Phase ρ₁ (g (siteMap (k - 1)))) * conj (peierlsOfRep ρ₁ μ₀ siteMap U (k - 1)) *
        u1Phase ρ₁ (g (siteMap k)) := by
    have hst : τ μ₀ (siteMap (k - 1)) = siteMap k := by
      rw [hstep (k - 1), sub_add_cancel]
    simp only [peierlsOfRep, U', Cell16GaugeWilson.gaugeAct, hst,
      u1Phase_mul, u1Phase_inv, map_mul, starRingEnd_self_apply]
  have hc : conj (u1Phase ρ₁ (g (siteMap k))) * u1Phase ρ₁ (g (siteMap k)) = 1 :=
    u1Phase_conj_mul ρ₁ (g (siteMap k))
  have hga : ∀ j : Fin T.N, (coupledGaugeAct τ ρ₁ siteMap g Φ).ofLp (U, j) =
      conj (u1Phase ρ₁ (g (siteMap j))) * Φ.ofLp (U', j) := fun _ => rfl
  rw [hga k, hga (k + 1), hga (k - 1), hf, hb]
  linear_combination
    -(T.t : ℂ) * (-peierlsOfRep ρ₁ μ₀ siteMap U k *
      conj (u1Phase ρ₁ (g (siteMap (k + 1)))) * Φ.ofLp (U', k + 1) -
      conj (peierlsOfRep ρ₁ μ₀ siteMap U (k - 1)) *
      conj (u1Phase ρ₁ (g (siteMap (k - 1)))) * Φ.ofLp (U', k - 1)) * hc

omit [DecidableEq G] in
/-- **Ley de Gauss acoplada**: el Hamiltoniano total acoplado `coupledHamiltonian` conmuta con
toda transformación gauge local simultánea sobre enlaces y fermiones. -/
theorem coupledHamiltonian_gauss {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (μ₀ : δ)
    {T : TightBindingChain} (siteMap : Fin T.N → ι)
    (hstep : ∀ k : Fin T.N, τ μ₀ (siteMap k) = siteMap (k + 1))
    (hcomm : ∀ r ∈ R, τ r.2.2 (τ r.2.1 r.1) = τ r.2.1 (τ r.2.2 r.1))
    (y v : ℝ) (g : ι → G) (Φ : CoupledSpace ι δ G T) :
    coupledHamiltonian ρ τ R lE lB T (peierlsOfRep ρ₁ μ₀ siteMap) y v
        (coupledGaugeAct τ ρ₁ siteMap g Φ) =
      coupledGaugeAct τ ρ₁ siteMap g
        (coupledHamiltonian ρ τ R lE lB T (peierlsOfRep ρ₁ μ₀ siteMap) y v Φ) := by
  simp only [coupledHamiltonian, LinearMap.add_apply]
  rw [coupledGaugeOp_gauss ρ τ R lE lB ρ₁ siteMap g Φ hcomm,
    coupledMatterOp_gauss τ ρ₁ μ₀ siteMap hstep y v g Φ]
  ext p
  simp only [coupledGaugeAct, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply, mul_add]

omit [DecidableEq G] in
/-- **Ley de Gauss acoplada para `coupledEnergyOp`**. -/
theorem coupledEnergyOp_gauss {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) (lE lB : ℝ)
    (ρ₁ : G →* Matrix.unitaryGroup (Fin 1) ℂ) (μ₀ : δ)
    {T : TightBindingChain} (siteMap : Fin T.N → ι)
    (hstep : ∀ k : Fin T.N, τ μ₀ (siteMap k) = siteMap (k + 1))
    (hcomm : ∀ r ∈ R, τ r.2.2 (τ r.2.1 r.1) = τ r.2.1 (τ r.2.2 r.1))
    (y v : ℝ) (g : ι → G) (Φ : CoupledSpace ι δ G T) :
    coupledEnergyOp ρ τ R lE lB T (peierlsOfRep ρ₁ μ₀ siteMap) y v
        (coupledGaugeAct τ ρ₁ siteMap g Φ) =
      coupledGaugeAct τ ρ₁ siteMap g
        (coupledEnergyOp ρ τ R lE lB T (peierlsOfRep ρ₁ μ₀ siteMap) y v Φ) := by
  set D : CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T :=
    coupledMatterOp T (peierlsOfRep ρ₁ μ₀ siteMap) y v - (T.E0 : ℂ) • LinearMap.id
  have hD : ∀ Ψ : CoupledSpace ι δ G T,
      D (coupledGaugeAct τ ρ₁ siteMap g Ψ) = coupledGaugeAct τ ρ₁ siteMap g (D Ψ) := by
    intro Ψ
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [coupledMatterOp_gauss τ ρ₁ μ₀ siteMap hstep y v g Ψ]
    ext p
    simp only [coupledGaugeAct, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change coupledGaugeOp ρ τ R lE lB T (coupledGaugeAct τ ρ₁ siteMap g Φ) +
      D (D (coupledGaugeAct τ ρ₁ siteMap g Φ)) =
    coupledGaugeAct τ ρ₁ siteMap g (coupledGaugeOp ρ τ R lE lB T Φ + D (D Φ))
  rw [coupledGaugeOp_gauss ρ τ R lE lB ρ₁ siteMap g Φ hcomm, hD, hD]
  ext p
  simp only [coupledGaugeAct, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply, mul_add]

omit [Group G] [DecidableEq G] in
/-- **Cota de masa fermiónica acoplada (independiente de la configuración gauge)**:
para `N` par y cualquier campo dinámico de enlaces `peierls`,
`|y v| ‖Φ‖ ≤ ‖(coupledMatterOp - E₀ id) Φ‖`. -/
theorem coupledMatterOp_gap_norm (T : TightBindingChain) (hN : Even T.N)
    (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) (Φ : CoupledSpace ι δ G T) :
    SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖ ≤
      ‖coupledMatterOp T peierls y v Φ - (T.E0 : ℂ) • Φ‖ := by
  set D : CoupledSpace ι δ G T := coupledMatterOp T peierls y v Φ - (T.E0 : ℂ) • Φ
  have hsq : (SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖) ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [mul_pow, SquatterManUnifiedChain.yukawaMass, sq_abs,
      norm_sq_eq_sum_fermionSlice Φ, norm_sq_eq_sum_fermionSlice D, Finset.mul_sum]
    refine Finset.sum_le_sum fun U _ => ?_
    have hslice : fermionSlice D U =
        peierlsStaggeredHamiltonian T (peierls U) (y * v) (fermionSlice Φ U) -
          (T.E0 : ℂ) • fermionSlice Φ U := by
      apply QuantumMechanics.FiniteHilbertSpace.ext
      ext k
      rfl
    rw [hslice, peierls_norm_sq_identity T hN (peierls U) (y * v) (fermionSlice Φ U)]
    linarith [sq_nonneg ‖peierlsHoppingOp T (peierls U) (fermionSlice Φ U)‖]
  nlinarith [mul_nonneg (abs_nonneg (y * v)) (norm_nonneg Φ), norm_nonneg D]

omit [DecidableEq G] in
/-- **Cota inferior global de `coupledEnergyOp`**: `(y v)² ‖Φ‖² ≤ Re ⟨Φ, coupledEnergyOp Φ⟩`. -/
theorem coupledEnergyOp_lower_bound {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) {lE lB : ℝ} (hE : 0 ≤ lE) (hB : 0 ≤ lB)
    (T : TightBindingChain) (hN : Even T.N)
    (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) (Φ : CoupledSpace ι δ G T) :
    (y * v) ^ 2 * ‖Φ‖ ^ 2 ≤
      (inner ℂ Φ (coupledEnergyOp ρ τ R lE lB T peierls y v Φ)).re := by
  set D : CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T :=
    coupledMatterOp T peierls y v - (T.E0 : ℂ) • LinearMap.id
  have hD : D.IsSymmetric := by
    intro a b
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [coupledMatterOp_isSymmetric T peierls y v a b]
  have hg : 0 ≤ (inner ℂ Φ (coupledGaugeOp ρ τ R lE lB T Φ)).re := by
    rw [inner_eq_sum_gaugeSlice, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ham_nonneg ρ τ R hE hB (gaugeSlice Φ k)
  have hm : (y * v) ^ 2 * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (D (D Φ))).re := by
    have heq : (inner ℂ Φ (D (D Φ))).re = ‖D Φ‖ ^ 2 := by
      rw [← hD Φ (D Φ)]
      exact @inner_self_eq_norm_sq ℂ _ _ _ _ (D Φ)
    rw [heq]
    have hgn : SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖ ≤ ‖D Φ‖ :=
      coupledMatterOp_gap_norm T hN peierls y v Φ
    have hsq : (SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖) ^ 2 ≤ ‖D Φ‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg (y * v)) (norm_nonneg Φ)) hgn 2
    have hm2 : (SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖) ^ 2 = (y * v) ^ 2 * ‖Φ‖ ^ 2 := by
      rw [mul_pow, SquatterManUnifiedChain.yukawaMass, sq_abs]
    linarith
  change (y * v) ^ 2 * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (coupledGaugeOp ρ τ R lE lB T Φ + D (D Φ))).re
  rw [inner_add_right, Complex.add_re]
  linarith

omit [DecidableEq G] in
/-- **Cota inferior de `coupledEnergyOp` en estados gauge-excitados**:
si `∀ k, ∑ U, Φ(U, k) = 0`, entonces `(lE + (y v)²) ‖Φ‖² ≤ Re ⟨Φ, coupledEnergyOp Φ⟩`. -/
theorem coupledEnergyOp_excited_lower_bound {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) {lE lB : ℝ} (hE : 0 ≤ lE) (hB : 0 ≤ lB)
    (T : TightBindingChain) (hN : Even T.N)
    (peierls : Conf ι δ G → Fin T.N → ℂ) (y v : ℝ) (Φ : CoupledSpace ι δ G T)
    (h0 : ∀ k : Fin T.N, ∑ U, Φ.ofLp (U, k) = 0) :
    (lE + (y * v) ^ 2) * ‖Φ‖ ^ 2 ≤
      (inner ℂ Φ (coupledEnergyOp ρ τ R lE lB T peierls y v Φ)).re := by
  set D : CoupledSpace ι δ G T →ₗ[ℂ] CoupledSpace ι δ G T :=
    coupledMatterOp T peierls y v - (T.E0 : ℂ) • LinearMap.id
  have hD : D.IsSymmetric := by
    intro a b
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [coupledMatterOp_isSymmetric T peierls y v a b]
  have hg : lE * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (coupledGaugeOp ρ τ R lE lB T Φ)).re := by
    rw [norm_sq_eq_sum_gaugeSlice Φ, Finset.mul_sum, inner_eq_sum_gaugeSlice, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact KogutSusskindGap.gap_ham ρ τ R hE hB (gaugeSlice Φ k) (h0 k)
  have hm : (y * v) ^ 2 * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (D (D Φ))).re := by
    have heq : (inner ℂ Φ (D (D Φ))).re = ‖D Φ‖ ^ 2 := by
      rw [← hD Φ (D Φ)]
      exact @inner_self_eq_norm_sq ℂ _ _ _ _ (D Φ)
    rw [heq]
    have hgn : SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖ ≤ ‖D Φ‖ :=
      coupledMatterOp_gap_norm T hN peierls y v Φ
    have hsq : (SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖) ^ 2 ≤ ‖D Φ‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg (y * v)) (norm_nonneg Φ)) hgn 2
    have hm2 : (SquatterManUnifiedChain.yukawaMass y v * ‖Φ‖) ^ 2 = (y * v) ^ 2 * ‖Φ‖ ^ 2 := by
      rw [mul_pow, SquatterManUnifiedChain.yukawaMass, sq_abs]
    linarith
  change (lE + (y * v) ^ 2) * ‖Φ‖ ^ 2 ≤
    (inner ℂ Φ (coupledGaugeOp ρ τ R lE lB T Φ + D (D Φ))).re
  rw [inner_add_right, Complex.add_re]
  linarith

omit [DecidableEq G] in
/-- **Cota inferior sobre autovalores reales de `coupledEnergyOp`**:
todo autovalor cumple `(y v)² ≤ E`, y en estados ortogonales a constantes gauge en cada sitio
cumple `lE + (y v)² ≤ E`. -/
theorem coupledEnergyOp_eigenvalue_lower_bound {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) {lE lB : ℝ} (hE : 0 ≤ lE) (hB : 0 ≤ lB)
    (T : TightBindingChain) (hN : Even T.N)
    (peierls : Conf ι δ G → Fin T.N → ℂ) (y v E : ℝ) {Φ : CoupledSpace ι δ G T}
    (hΦ : Φ ≠ 0) (heig : coupledEnergyOp ρ τ R lE lB T peierls y v Φ = (E : ℂ) • Φ) :
    (y * v) ^ 2 ≤ E ∧
    ((∀ k : Fin T.N, ∑ U, Φ.ofLp (U, k) = 0) → lE + (y * v) ^ 2 ≤ E) := by
  have hpos : 0 < ‖Φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΦ)
  have hval : (inner ℂ Φ (coupledEnergyOp ρ τ R lE lB T peierls y v Φ)).re = E * ‖Φ‖ ^ 2 := by
    rw [heig, inner_smul_right, Complex.re_ofReal_mul]
    exact congrArg (E * ·) (@inner_self_eq_norm_sq ℂ _ _ _ _ Φ)
  constructor
  · have h := coupledEnergyOp_lower_bound ρ τ R hE hB T hN peierls y v Φ
    rw [hval] at h
    exact le_of_mul_le_mul_right h hpos
  · intro h0
    have h := coupledEnergyOp_excited_lower_bound ρ τ R hE hB T hN peierls y v Φ h0
    rw [hval] at h
    exact le_of_mul_le_mul_right h hpos

omit [Group G] [DecidableEq G] in
lemma coupledMatterOp_rayleigh_lower_bound (T : TightBindingChain)
    (peierls : Conf ι δ G → Fin T.N → ℂ) (hunit : ∀ U k, ‖peierls U k‖ ≤ 1)
    (y v : ℝ) (Φ : CoupledSpace ι δ G T) :
    (T.E0 - |y * v| - 2 * |T.t|) * ‖Φ‖ ^ 2 ≤
      (inner ℂ Φ (coupledMatterOp T peierls y v Φ)).re := by
  rw [norm_sq_eq_sum_fermionSlice Φ, Finset.mul_sum, inner_eq_sum_fermionSlice, Complex.re_sum]
  refine Finset.sum_le_sum fun U _ => ?_
  set ψ := fermionSlice Φ U
  set H_u := peierlsYukawaHamiltonian T (peierls U) y v
  have hdecomp : H_u ψ = (T.E0 : ℂ) • ψ + (peierlsHoppingOp T (peierls U) ψ +
      ((y * v : ℝ) : ℂ) • SquatterManUnifiedChain.sublatticeOp T ψ) := by
    simp only [H_u, peierlsYukawaHamiltonian, peierlsStaggeredHamiltonian,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    abel
  change (T.E0 - |y * v| - 2 * |T.t|) * ‖ψ‖ ^ 2 ≤ (⟪ψ, H_u ψ⟫_ℂ).re
  rw [hdecomp, inner_add_right, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.add_re]
  have hE0 : ((T.E0 : ℂ) * ⟪ψ, ψ⟫_ℂ).re = T.E0 * ‖ψ‖ ^ 2 := by
    rw [Complex.re_ofReal_mul]
    exact congrArg (T.E0 * ·) (@inner_self_eq_norm_sq ℂ _ _ _ _ ψ)
  have hhop : -(2 * |T.t| * ‖ψ‖ ^ 2) ≤ (⟪ψ, peierlsHoppingOp T (peierls U) ψ⟫_ℂ).re := by
    have h1 := Complex.abs_re_le_norm (⟪ψ, peierlsHoppingOp T (peierls U) ψ⟫_ℂ)
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ψ (peierlsHoppingOp T (peierls U) ψ)
    have h3 := norm_peierlsHoppingOp_le T (hunit U) ψ
    have h4 : ‖ψ‖ * ‖peierlsHoppingOp T (peierls U) ψ‖ ≤ 2 * |T.t| * ‖ψ‖ ^ 2 := by
      nlinarith [norm_nonneg ψ]
    linarith [neg_abs_le (⟪ψ, peierlsHoppingOp T (peierls U) ψ⟫_ℂ).re]
  have hmass : -(|y * v| * ‖ψ‖ ^ 2) ≤
      (⟪ψ, ((y * v : ℝ) : ℂ) • SquatterManUnifiedChain.sublatticeOp T ψ⟫_ℂ).re := by
    have h1 := Complex.abs_re_le_norm
      (⟪ψ, ((y * v : ℝ) : ℂ) • SquatterManUnifiedChain.sublatticeOp T ψ⟫_ℂ)
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ψ
      (((y * v : ℝ) : ℂ) • SquatterManUnifiedChain.sublatticeOp T ψ)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      SquatterManUnifiedChain.norm_sublatticeOp] at h2
    have h4 : ‖ψ‖ * (|y * v| * ‖ψ‖) = |y * v| * ‖ψ‖ ^ 2 := by ring
    linarith [neg_abs_le (⟪ψ, ((y * v : ℝ) : ℂ) • SquatterManUnifiedChain.sublatticeOp T ψ⟫_ℂ).re]
  rw [hE0]
  linarith

omit [DecidableEq G] in
/-- **Cota inferior global de `coupledHamiltonian`** (enlaces acotados `‖peierls U k‖ ≤ 1`). -/
theorem coupledHamiltonian_lower_bound {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) {lE lB : ℝ} (hE : 0 ≤ lE) (hB : 0 ≤ lB)
    (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ)
    (hunit : ∀ U k, ‖peierls U k‖ ≤ 1) (y v : ℝ) (Φ : CoupledSpace ι δ G T) :
    (T.E0 - |y * v| - 2 * |T.t|) * ‖Φ‖ ^ 2 ≤
      (inner ℂ Φ (coupledHamiltonian ρ τ R lE lB T peierls y v Φ)).re := by
  have hg : 0 ≤ (inner ℂ Φ (coupledGaugeOp ρ τ R lE lB T Φ)).re := by
    rw [inner_eq_sum_gaugeSlice, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ham_nonneg ρ τ R hE hB (gaugeSlice Φ k)
  have hm := coupledMatterOp_rayleigh_lower_bound T peierls hunit y v Φ
  simp only [coupledHamiltonian, LinearMap.add_apply, inner_add_right, Complex.add_re]
  linarith

omit [DecidableEq G] in
/-- **Cota inferior de `coupledHamiltonian` en estados gauge-excitados**
(`∀ k, ∑ U, Φ(U, k) = 0`). -/
theorem coupledHamiltonian_excited_lower_bound {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ)) {lE lB : ℝ} (hE : 0 ≤ lE) (hB : 0 ≤ lB)
    (T : TightBindingChain) (peierls : Conf ι δ G → Fin T.N → ℂ)
    (hunit : ∀ U k, ‖peierls U k‖ ≤ 1) (y v : ℝ) (Φ : CoupledSpace ι δ G T)
    (h0 : ∀ k : Fin T.N, ∑ U, Φ.ofLp (U, k) = 0) :
    (lE + T.E0 - |y * v| - 2 * |T.t|) * ‖Φ‖ ^ 2 ≤
      (inner ℂ Φ (coupledHamiltonian ρ τ R lE lB T peierls y v Φ)).re := by
  have hg : lE * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (coupledGaugeOp ρ τ R lE lB T Φ)).re := by
    rw [norm_sq_eq_sum_gaugeSlice Φ, Finset.mul_sum, inner_eq_sum_gaugeSlice, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ =>
      KogutSusskindGap.gap_ham ρ τ R hE hB (gaugeSlice Φ k) (h0 k)
  have hm := coupledMatterOp_rayleigh_lower_bound T peierls hunit y v Φ
  simp only [coupledHamiltonian, LinearMap.add_apply, inner_add_right, Complex.add_re]
  linarith

end CoupledDynamics

/-! ## 5. Cruce gauge–Dirac transversal y teorema maestro de cuatro sectores -/

theorem transverseFloor_le_half (L : ℝ) : KogutSusskindBridge.transverseFloor L ≤ 1 / 2 := by
  unfold KogutSusskindBridge.transverseFloor
  calc Real.sqrt (min (1 / 4) (KogutSusskindBridge.massSq 4 / L ^ 2))
      ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (min_le_left _ _)
    _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)

/-- Umbral maestro que unifica `kogutSusskindGap`, `glueballGap`, `transverseFloor` y
`yukawaMass`. -/
def unifiedMasterGap (ks : KogutSusskindBridge.KogutSusskindParams) (L σ : ℝ) (R_loop : ℕ)
    (y v : ℝ) : ℝ :=
  min (KogutSusskindBridge.totalUnifiedGap ks L σ R_loop) (SquatterManUnifiedChain.yukawaMass y v)

theorem unifiedMasterGap_pos (ks : KogutSusskindBridge.KogutSusskindParams)
    {L σ y v : ℝ} {R_loop : ℕ}
    (hL : 0 < L) (hσ : 0 < σ) (hRloop : 0 < R_loop) (hy : y ≠ 0) (hv : v ≠ 0) :
    0 < unifiedMasterGap ks L σ R_loop y v :=
  lt_min (KogutSusskindBridge.totalUnifiedGap_pos ks L hL σ hσ R_loop hRloop)
    (SquatterManUnifiedChain.yukawaMass_pos hy hv)

/-- **Teorema maestro unificado de los cuatro sectores**:
con parámetros compatibles de red finita, Wilson loop y Yukawa escalonado, certifica
simultáneamente bajo `Δ := unifiedMasterGap ks L σ R_loop y v > 0`:
1. Espectro libre de amarre fuerte (`hasEigenvalue_hamiltonian_iff`) y recuperación exacta en
   `v = 0, lB = 0, u ≡ 1`.
2. Brecha espectral de Kogut–Susskind (`spectral_gap`), cuantización entera `≥ 1` de `elecTotal`
   y cota glueball `Δ ≤ σ * R_loop`.
3. Costura dinámica (`coupledHamiltonian` y `coupledEnergyOp` hermíticos), cota fermiónica
   `Δ ‖Φ‖ ≤ ‖(coupledMatterOp - E₀ I) Φ‖` independiente de `u`, y piso gauge-excitado
   `(Δ + Δ²) ‖Φ‖² ≤ Re ⟨Φ, coupledEnergyOp Φ⟩`.
4. Sector Dirac transversal con enlaces `PureU1GaugeLink` en `ℤ³ × ZMod 3`:
   `Δ ‖χ‖ ≤ (1/2) ‖χ‖ ≤ ‖(A_u1 + Mw) χ‖` y `Δ ≤ 1/2 ≤ |E|`. -/
theorem unified_four_sector_master_bridge
    {ι δ G : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
    [Group G] [Fintype G] [DecidableEq G] {n m : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (τ : δ → ι ≃ ι) (R : Finset (ι × δ × δ))
    {lE lB L t_w t_w' y v : ℝ} {R_loop : ℕ}
    (hE : 0 < lE) (hB : 0 ≤ lB) (hsmall : lB * (2 * (n : ℝ) * (R.card : ℝ)) < lE)
    (hm : Module.finrank ℂ (EH ι δ G) = m)
    (hL : 0 < L) (htw : 0 < t_w) (htw' : t_w < t_w') (hRloop : 0 < R_loop)
    (hy : y ≠ 0) (hv : v ≠ 0)
    (T : TightBindingChain) (hTN : Even T.N)
    (peierls : Conf ι δ G → Fin T.N → ℂ)
    (Uy : DiracGapGaugeInvariant.PureU1GaugeLink LatticeFiberDirac.τy)
    (Uz : DiracGapGaugeInvariant.PureU1GaugeLink LatticeFiberDirac.τz) :
    let ks : KogutSusskindBridge.KogutSusskindParams := ⟨lE, lB, n, R.card, hE, hB, hsmall⟩
    let σ := KogutSusskindBridge.stringTension t_w t_w'
    let Δ := unifiedMasterGap ks L σ R_loop y v
    0 < Δ ∧
    -- 1. Amarre fuerte y recuperación libre
    ((∀ E : ℂ, Module.End.HasEigenvalue T.hamiltonian E ↔
        ∃ k : T.QuantaWaveNumber, E = (T.energyEigenvalue k : ℂ)) ∧
      ∀ ψf : T.HilbertSpace,
        coupledHamiltonian ρ τ R lE 0 T (fun _ _ => (1 : ℂ)) y 0
          (tensorState (WithLp.toLp 2 (one : State ι δ G)) ψf) =
          tensorState (WithLp.toLp 2 (one : State ι δ G)) (T.hamiltonian ψf)) ∧
    -- 2. Sector Kogut–Susskind y Wilson area law
    ((∃ i0 : Fin m,
        (HE_isSymmetric (ρ := ρ) (τ := τ) (R := R) (lE := lE) (lB := lB)).eigenvalues hm i0
          ≤ lB * (2 * (n : ℝ) * (R.card : ℝ)) ∧
        ∀ i, i ≠ i0 →
          Δ ≤ (HE_isSymmetric (ρ := ρ) (τ := τ) (R := R) (lE := lE) (lB := lB)).eigenvalues hm i) ∧
      (∀ {lam : ℂ} {ψ : State ι δ G}, ψ ≠ 0 → ∑ U, ψ U = 0 → elecTotal ψ = lam • ψ →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card (δ × ι) ∧ lam = (k : ℂ)) ∧
      Δ ≤ KogutSusskindBridge.glueballGap σ R_loop) ∧
    -- 3. Costura dinámica Peierls + Yukawa + Kogut–Susskind
    ((coupledHamiltonian ρ τ R lE lB T peierls y v).IsSymmetric ∧
      (coupledEnergyOp ρ τ R lE lB T peierls y v).IsSymmetric ∧
      (∀ Φ : CoupledSpace ι δ G T,
        Δ * ‖Φ‖ ≤ ‖coupledMatterOp T peierls y v Φ - (T.E0 : ℂ) • Φ‖) ∧
      (∀ Φ : CoupledSpace ι δ G T, (∀ k : Fin T.N, ∑ U, Φ.ofLp (U, k) = 0) →
        (Δ + Δ ^ 2) * ‖Φ‖ ^ 2 ≤
          (inner ℂ Φ (coupledEnergyOp ρ τ R lE lB T peierls y v Φ)).re)) ∧
    -- 4. Sector gauge–Dirac transversal (ℤ³ × ZMod 3)
    ((∀ χ : LatticeFiberDirac.H,
        Δ * ‖χ‖ ≤ ‖(DiracGapGaugeInvariant.A_u1 Uy.toU1GaugeLink Uz.toU1GaugeLink +
          LatticeFiberDirac.Mw) χ‖) ∧
      (∀ (_ : ∀ χ : LatticeFiberDirac.H,
            LatticeFiberDirac.Tx ((DiracGapGaugeInvariant.A_u1 Uy.toU1GaugeLink Uz.toU1GaugeLink +
              LatticeFiberDirac.Mw) χ) =
            -(DiracGapGaugeInvariant.A_u1 Uy.toU1GaugeLink Uz.toU1GaugeLink +
              LatticeFiberDirac.Mw) (LatticeFiberDirac.Tx χ))
          {E : ℝ} {χ : LatticeFiberDirac.H}, χ ≠ 0 →
          (LatticeFiberDirac.Tx + (DiracGapGaugeInvariant.A_u1 Uy.toU1GaugeLink Uz.toU1GaugeLink +
            LatticeFiberDirac.Mw)) χ = (E : ℂ) • χ →
          Δ ≤ |E|)) := by
  intro ks σ Δ
  have hσ : 0 < σ := KogutSusskindBridge.stringTension_pos htw htw'
  have hΔpos : 0 < Δ := unifiedMasterGap_pos ks hL hσ hRloop hy hv
  have hΔ_tot : Δ ≤ KogutSusskindBridge.totalUnifiedGap ks L σ R_loop := min_le_left _ _
  have hΔ_m : Δ ≤ SquatterManUnifiedChain.yukawaMass y v := min_le_right _ _
  have hΔ_ks : Δ ≤ KogutSusskindBridge.kogutSusskindGap ks :=
    hΔ_tot.trans (min_le_left _ _)
  have hΔ_glue : Δ ≤ KogutSusskindBridge.glueballGap σ R_loop :=
    hΔ_tot.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_trans : Δ ≤ KogutSusskindBridge.transverseFloor L :=
    hΔ_tot.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΔ_lE : Δ ≤ lE := by
    have hnonneg : 0 ≤ lB * (2 * (n : ℝ) * (R.card : ℝ)) := by positivity
    unfold KogutSusskindBridge.kogutSusskindGap at hΔ_ks
    linarith
  have hΔ_half : Δ ≤ 1 / 2 := hΔ_trans.trans (transverseFloor_le_half L)
  obtain ⟨i0, hi0, hall⟩ := spectral_gap (le_of_lt hE) hB hsmall hm
  refine ⟨hΔpos,
    ⟨T.hasEigenvalue_hamiltonian_iff,
      fun ψf => (coupledHamiltonian_free_limit ρ τ R lE lB T y
        (WithLp.toLp 2 (one : State ι δ G)) ψf).2.1⟩,
    ⟨⟨i0, hi0, fun i hi => hΔ_lE.trans (hall i hi)⟩,
      fun hψ h0 heig => elecTotal_eigenvalue_nat_ge_one hψ h0 heig,
      hΔ_glue⟩,
    ⟨coupledHamiltonian_isSymmetric ρ τ R lE lB T peierls y v,
      coupledEnergyOp_isSymmetric ρ τ R lE lB T peierls y v,
      fun Φ => (mul_le_mul_of_nonneg_right hΔ_m (norm_nonneg Φ)).trans
        (coupledMatterOp_gap_norm T hTN peierls y v Φ),
      fun Φ h0 => ?_⟩,
    ⟨fun χ => (mul_le_mul_of_nonneg_right hΔ_half (norm_nonneg χ)).trans
        (DiracGapGaugeInvariant.pure_gauge_dirac_norm_ge Uy Uz χ),
      fun hTx_rest _ _ hχ hEd => hΔ_half.trans
        (DiracGapGaugeInvariant.abs_energy_ge_of_anticomm
          (DiracGapGaugeInvariant.A_u1_isSymmetric Uy.toU1GaugeLink Uz.toU1GaugeLink)
          (DiracGapGaugeInvariant.A_u1_Mw Uy.toU1GaugeLink Uz.toU1GaugeLink)
          hTx_rest hχ hEd)⟩⟩
  have hΔ_sq : Δ ^ 2 ≤ (y * v) ^ 2 := by
    have : (SquatterManUnifiedChain.yukawaMass y v) ^ 2 = (y * v) ^ 2 := by
      rw [SquatterManUnifiedChain.yukawaMass, sq_abs]
    nlinarith [le_of_lt hΔpos, hΔ_m]
  have hlow := coupledEnergyOp_excited_lower_bound ρ τ R (le_of_lt hE) hB T hTN peierls y v Φ h0
  nlinarith [sq_nonneg ‖Φ‖]

/-! ## 6. Dependencia en `d`, vínculo con `Ad` / `Spacetime` y límite `a → 0, V → ∞` -/

/-- La dimensión real del espacio-tiempo de `KogutSusskindBridge` es exactamente `4`. -/
theorem spacetime_finrank_eq_four :
    Module.finrank ℝ KogutSusskindBridge.Spacetime = 4 := by
  exact finrank_euclideanSpace_fin

/-- La matriz de transporte no normalizada `TransportPosition.Ad d` coincide exactamente con la
matriz de adyacencia de Mathlib `(SimpleGraph.pathGraph d).adjMatrix ℂ`. -/
theorem Ad_eq_mathlib_pathGraph_adjMatrix (d : ℕ) :
    TransportPosition.Ad d = (SimpleGraph.pathGraph d).adjMatrix ℂ := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  unfold TransportPosition.Ad
  by_cases h : TransportPosition.MinStep i j
  · have hadj : (SimpleGraph.pathGraph d).Adj i j := TransportPosition.minStep_iff_adj.mp h
    simp [h, hadj]
  · have hnot : ¬ (SimpleGraph.pathGraph d).Adj i j := fun hadj =>
      h (TransportPosition.minStep_iff_adj.mpr hadj)
    simp [h, hnot]

/-- Todo canal local y completo `PathUniqueness.LocalChannel d` tiene como matriz de adyacencia
de Mathlib exactamente `TransportPosition.Ad d`. -/
theorem localChannel_adjMatrix_eq_Ad {d : ℕ} (C : PathUniqueness.LocalChannel d)
    [DecidableRel C.graph.Adj] :
    C.graph.adjMatrix ℂ = TransportPosition.Ad d := by
  ext i j
  rw [Ad_eq_mathlib_pathGraph_adjMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  have hiff : C.graph.Adj i j ↔ (SimpleGraph.pathGraph d).Adj i j := by
    rw [PathUniqueness.graph_eq_pathGraph C]
  by_cases h : C.graph.Adj i j
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Los elementos de matriz del Hamiltoniano de amarre fuerte con fronteras abiertas usan
exactamente `TransportPosition.Ad T.N` (la matriz de adyacencia de Mathlib de `pathGraph T.N`). -/
theorem openTightBinding_matrix_uses_Ad (T : TightBindingChain) (m n : Fin T.N) :
    ⟪(|m⟩ : T.HilbertSpace), T.openHamiltonian |n⟩⟫_ℂ =
      (T.E0 : ℂ) * (1 : Matrix (Fin T.N) (Fin T.N) ℂ) m n -
        (T.t : ℂ) * TransportPosition.Ad T.N m n := by
  rw [Ad_eq_mathlib_pathGraph_adjMatrix, T.inner_openHamiltonian_eq_adjMatrix m n]

/-- La misma dimensión `d : ℕ` indexa `Ad d = (SimpleGraph.pathGraph d).adjMatrix ℂ`, `Fin d`,
el espacio cuántico `TransportPosition.Hd d = EuclideanSpace ℂ (Fin d)` y `EuclideanSpace ℝ (Fin d)`. -/
theorem same_d_Ad_and_euclideanSpace (d : ℕ) :
    TransportPosition.Ad d = (SimpleGraph.pathGraph d).adjMatrix ℂ ∧
    Fintype.card (Fin d) = d ∧
    Module.finrank ℂ (TransportPosition.Hd d) = d ∧
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d ∧
    Module.finrank ℂ (TransportPosition.Hd d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hc : Module.finrank ℂ (TransportPosition.Hd d) = d := finrank_euclideanSpace_fin
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  exact ⟨Ad_eq_mathlib_pathGraph_adjMatrix d, Fintype.card_fin d, hc, hr, hc.trans hr.symm⟩

/-- Toda matriz diagonal conmuta con el operador de posición `TransportPosition.PdOp d`:
la no conmutatividad `[T_d, P_d] ≠ 0` exige necesariamente las entradas fuera de la diagonal
de `Ad d`. -/
theorem diagonal_commutes_with_Pd {d : ℕ} (D : Matrix (Fin d) (Fin d) ℂ)
    (hD : ∀ i j : Fin d, i ≠ j → D i j = 0) :
    SpectralExtremal.opCommutator (Matrix.toEuclideanLin D) (TransportPosition.PdOp d) = 0 := by
  have hmul : D * TransportPosition.Pd d = TransportPosition.Pd d * D := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · exact mul_comm _ _
      · intro k _ hki
        rw [TransportPosition.Pd_eq_zero_offdiag (Ne.symm hki), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
      · intro k _ hki
        rw [hD i k (Ne.symm hki), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · have hl : ∑ k : Fin d, D i k * TransportPosition.Pd d k j = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hkj : k = j
          · subst hkj; rw [hD i k hij, zero_mul]
          · rw [TransportPosition.Pd_eq_zero_offdiag hkj, mul_zero]
      have hr : ∑ k : Fin d, TransportPosition.Pd d i k * D k j = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hik : i = k
          · subst hik; rw [hD i j hij, mul_zero]
          · rw [TransportPosition.Pd_eq_zero_offdiag hik, zero_mul]
      rw [hl, hr]
  simp only [SpectralExtremal.opCommutator, TransportPosition.PdOp, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, hmul, sub_self]

/-- Para `d ≥ 2`, el defecto de Gram de `(T_d, P_d)` es estrictamente positivo si y solo si
`4 ≤ d`. -/
theorem defectGram_pos_iff {d : ℕ} (hd : 2 ≤ d) :
    0 < GramStep.defectGram d ↔ 4 ≤ d := by
  constructor
  · intro hpos
    by_contra hlt
    have hcases : d = 2 ∨ d = 3 := by omega
    have hzero : GramStep.defectGram d = 0 := (GramStep.gramStep_gram_eq_zero_iff hd).mpr hcases
    linarith
  · exact GramStep.gramStep_gram_pos

/-- Para `d ≥ 2`, el cuanto dimensional `DimensionalQuantum.dimQuantum d` es estrictamente
positivo si y solo si `4 ≤ d`. -/
theorem dimQuantum_pos_iff {d : ℕ} (hd : 2 ≤ d) :
    0 < DimensionalQuantum.dimQuantum d ↔ 4 ≤ d := by
  constructor
  · intro hpos
    by_contra hlt
    have hcases : d = 2 ∨ d = 3 := by omega
    have hzero : DimensionalQuantum.dimQuantum d = 0 :=
      (DimensionalQuantum.dimQuantum_eq_zero_iff hd).mpr hcases
    linarith
  · exact DimensionalQuantum.dimQuantum_pos

/-- **Necesidad de `Ad` de Mathlib para `ℝ⁴` y coincidencia exacta en `d = 4`**:
1. `TransportPosition.Ad 4 = (SimpleGraph.pathGraph 4).adjMatrix ℂ`.
2. La misma `d = 4` indexa `KogutSusskindBridge.Axis`, `TransportPosition.Hd 4` y
   `KogutSusskindBridge.Spacetime = EuclideanSpace ℝ (Fin 4)`.
3. Toda matriz diagonal conmuta con `PdOp 4`, mientras que `[TdOp 4, PdOp 4] ≠ 0`.
4. El defecto de Gram de `Ad d` se anula en `d = 2` y `d = 3`.
5. `4` es el menor entero `d ≥ 2` con `GramStep.defectGram d > 0`.
6. `4` es el menor entero `d ≥ 2` con `DimensionalQuantum.dimQuantum d > 0`.
7. `4` es también el menor tamaño no nulo de una familia de Clifford de Dirac
   (`Fermion.Dirac.isLeast_size_isCliffordFamily`).
8. En `d = 4`, `massSq 4 = 1/9` y `defectGram 4 = ((94 - 42 √5)/5) * (1/9) > 0`. -/
theorem ad_mathlib_necessary_for_R4 :
    TransportPosition.Ad 4 = (SimpleGraph.pathGraph 4).adjMatrix ℂ ∧
    (Fintype.card KogutSusskindBridge.Axis = 4 ∧
      Module.finrank ℂ (TransportPosition.Hd 4) = 4 ∧
      Module.finrank ℝ KogutSusskindBridge.Spacetime = 4 ∧
      Module.finrank ℂ (TransportPosition.Hd 4) =
        Module.finrank ℝ KogutSusskindBridge.Spacetime) ∧
    ((∀ D : Matrix (Fin 4) (Fin 4) ℂ, (∀ i j : Fin 4, i ≠ j → D i j = 0) →
        SpectralExtremal.opCommutator (Matrix.toEuclideanLin D) (TransportPosition.PdOp 4) = 0) ∧
      SpectralExtremal.opCommutator (TransportPosition.TdOp 4) (TransportPosition.PdOp 4) ≠ 0) ∧
    (GramStep.defectGram 2 = 0 ∧ GramStep.defectGram 3 = 0) ∧
    IsLeast (Set.ofPred fun d : ℕ => 2 ≤ d ∧ 0 < GramStep.defectGram d) 4 ∧
    IsLeast (Set.ofPred fun d : ℕ => 2 ≤ d ∧ 0 < DimensionalQuantum.dimQuantum d) 4 ∧
    IsLeast (Set.ofPred fun n : ℕ => n ≠ 0 ∧ ∃ γ : Fin 1 ⊕ Fin 3 → Matrix (Fin n) (Fin n) ℂ,
      Fermion.Dirac.IsCliffordFamily γ) 4 ∧
    (KogutSusskindBridge.massSq 4 = 1 / 9 ∧
      GramStep.defectGram 4 = ((94 - 42 * Real.sqrt 5) / 5) * (1 / 9) ∧
      0 < GramStep.defectGram 4) := by
  have hsame := same_d_Ad_and_euclideanSpace 4
  have hdef4 : GramStep.defectGram 4 = ((94 - 42 * Real.sqrt 5) / 5) * (1 / 9) := by
    rw [GramStep.gramStep_gram (by norm_num),
      show Gnomon.CoherenceConstantSq 4 - 1 = NS3ToStaggeredGap4.massSq 4 from rfl,
      NS3ToStaggeredGap4.massSq_four_eq]
    ring
  refine ⟨hsame.1,
    ⟨hsame.2.1, hsame.2.2.1, hsame.2.2.2.1, hsame.2.2.2.2⟩,
    ⟨fun D hD => diagonal_commutes_with_Pd D hD,
      TransportPosition.commutator_TdOp_PdOp_ne_zero 4 (by norm_num)⟩,
    ⟨(GramStep.gramStep_gram_eq_zero_iff (d := 2) (by norm_num)).mpr (Or.inl rfl),
      (GramStep.gramStep_gram_eq_zero_iff (d := 3) (by norm_num)).mpr (Or.inr rfl)⟩,
    ⟨⟨by norm_num, GramStep.gramStep_gram_pos le_rfl⟩,
      fun _ ⟨hd2, hpos⟩ => (defectGram_pos_iff hd2).mp hpos⟩,
    ⟨⟨by norm_num, DimensionalQuantum.dimQuantum_pos le_rfl⟩,
      fun _ ⟨hd2, hpos⟩ => (dimQuantum_pos_iff hd2).mp hpos⟩,
    Fermion.Dirac.isLeast_size_isCliffordFamily,
    ⟨KogutSusskindBridge.massSq_four, hdef4, GramStep.gramStep_gram_pos le_rfl⟩⟩

/-- Forma cerrada del defecto dimensional en `KogutSusskindBridge`: `massSq d = 1 / (d - 1)²`. -/
theorem bridge_massSq_eq_inv_sq (d : ℕ) :
    KogutSusskindBridge.massSq d = 1 / ((d : ℝ) - 1) ^ 2 := by
  unfold KogutSusskindBridge.massSq KogutSusskindBridge.CoherenceConstantSq
  ring

/-- Coincidencia exacta entre `KogutSusskindBridge.massSq d` y `(commutatorConstant d / 2)²`
proveniente de `Td = Ad / ρ_d` y `Pd`. -/
theorem bridge_massSq_eq_commutatorConstant_half_sq {d : ℕ} (hd : 2 ≤ d) :
    KogutSusskindBridge.massSq d = (NRSInequality.commutatorConstant d / 2) ^ 2 := by
  rw [bridge_massSq_eq_inv_sq, NRSInequality.commutatorConstant_half_sq hd]

/-- **Vínculo explícito entre `TransportPosition.Ad`, `KogutSusskindBridge.massSq` y
`NS3ToStaggeredGap4.massSq`**:
el exceso de Robertson–Schrödinger del operador de transporte `Td d = Ad d / ρ_d` factoriza como
`NS3ToStaggeredGap4.massSq d * KogutSusskindBridge.massSq d`, se anula si y solo si `d = 2 ∨ d = 3`,
y en `d = 4 = finrank ℝ Spacetime` es estrictamente positivo (`((94 - 42 √5)/5) * (1/9)`). -/
theorem ad_robertson_excess_eq_product {d : ℕ} (hd : 2 ≤ d) :
    (TransportPosition.Td d =
      fun i j => TransportPosition.Ad d i j / (TransportPosition.rho d : ℂ)) ∧
    (NRSInequality.variance (TransportPosition.TdOp d) (NRSInequality.maxCurrentState d) *
        NRSInequality.variance (TransportPosition.PdOp d) (NRSInequality.maxCurrentState d) -
      (NRSInequality.covariance (TransportPosition.TdOp d) (TransportPosition.PdOp d)
          (NRSInequality.maxCurrentState d) ^ 2 +
        (NRSInequality.commutatorConstant d / 2) ^ 2) =
      NS3ToStaggeredGap4.massSq d * KogutSusskindBridge.massSq d) ∧
    (NS3ToStaggeredGap4.massSq d * KogutSusskindBridge.massSq d = 0 ↔ d = 2 ∨ d = 3) ∧
    (d = Module.finrank ℝ KogutSusskindBridge.Spacetime →
      NS3ToStaggeredGap4.massSq d * KogutSusskindBridge.massSq d =
        ((94 - 42 * Real.sqrt 5) / 5) * (1 / 9) ∧
      0 < NS3ToStaggeredGap4.massSq d * KogutSusskindBridge.massSq d) := by
  have hprod : NRSInequality.variance (TransportPosition.TdOp d) (NRSInequality.maxCurrentState d) *
      NRSInequality.variance (TransportPosition.PdOp d) (NRSInequality.maxCurrentState d) -
    (NRSInequality.covariance (TransportPosition.TdOp d) (TransportPosition.PdOp d)
        (NRSInequality.maxCurrentState d) ^ 2 +
      (NRSInequality.commutatorConstant d / 2) ^ 2) =
    NS3ToStaggeredGap4.massSq d * KogutSusskindBridge.massSq d := by
    rw [NS3ToStaggeredGap4.measurable_gap_eq_dimensional hd, bridge_massSq_eq_inv_sq]
    ring
  refine ⟨rfl, hprod, ?_, ?_⟩
  · rw [← hprod]
    exact NS3ToStaggeredGap4.measurable_gap_eq_zero_iff hd
  · intro hd4
    rw [spacetime_finrank_eq_four] at hd4
    subst hd4
    rw [NS3ToStaggeredGap4.massSq_four_eq, KogutSusskindBridge.massSq_four]
    refine ⟨rfl, mul_pos ?_ (by norm_num)⟩
    rw [← NS3ToStaggeredGap4.massSq_four_eq]
    exact NS3ToStaggeredGap4.massSq_four_pos

/-- **Parte del piso que depende únicamente de `d = 4`** (independiente del grupo gauge `G`,
de la red finita `ι, δ, R` y de los parámetros de enlace): incluye `finrank ℝ Spacetime = 4`,
`massSq 4 = 1/9 > 0`, `0 < transverseFloor L ≤ 1/2`, la transición `d = 3 → d = 4` y el
certificado `DimensionalQuantum.dimQuantum_certificate`. -/
theorem d4_floor_independent_of_lattice (L : ℝ) (hL : 0 < L) :
    Module.finrank ℝ KogutSusskindBridge.Spacetime = 4 ∧
    KogutSusskindBridge.massSq 4 = 1 / 9 ∧
    0 < KogutSusskindBridge.massSq 4 ∧
    0 < KogutSusskindBridge.transverseFloor L ∧
    KogutSusskindBridge.transverseFloor L ≤ 1 / 2 ∧
    NS3ToStaggeredGap4.massSq 3 = 0 ∧
    0 < NS3ToStaggeredGap4.massSq 4 ∧
    (DimensionalQuantum.dimQuantum 2 = 0 ∧ DimensionalQuantum.dimQuantum 3 = 0 ∧
      (∀ d, 4 ≤ d → 0 < DimensionalQuantum.dimQuantum d) ∧
      (∀ d, 4 ≤ d → DimensionalQuantum.dimQuantum 4 ≤ DimensionalQuantum.dimQuantum d) ∧
      (∀ d, 4 ≤ d → DimensionalQuantum.dimQuantum d < Gnomon.deltaInf) ∧
      0 < Gnomon.deltaInf ∧ Tendsto DimensionalQuantum.dimQuantum atTop (𝓝 Gnomon.deltaInf)) :=
  ⟨spacetime_finrank_eq_four,
    KogutSusskindBridge.massSq_four,
    KogutSusskindBridge.massSq_pos 4 le_rfl,
    KogutSusskindBridge.transverseFloor_pos L hL,
    transverseFloor_le_half L,
    NS3ToStaggeredGap4.massSq_three,
    NS3ToStaggeredGap4.massSq_four_pos,
    DimensionalQuantum.dimQuantum_certificate⟩

/-- Fórmula exacta del piso transversal en régimen corto `0 < L ≤ 2/3`. -/
theorem transverseFloor_eq_half_of_le {L : ℝ} (hL0 : 0 < L) (hL : L ≤ 2 / 3) :
    KogutSusskindBridge.transverseFloor L = 1 / 2 := by
  unfold KogutSusskindBridge.transverseFloor
  rw [KogutSusskindBridge.massSq_four]
  have hle : (1 / 4 : ℝ) ≤ (1 / 9) / L ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hL0)]
    nlinarith
  rw [min_eq_left hle, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Fórmula exacta del piso transversal en régimen largo `L ≥ 2/3`: `1 / (3 L)`. -/
theorem transverseFloor_eq_inv_three_mul {L : ℝ} (hL : 2 / 3 ≤ L) :
    KogutSusskindBridge.transverseFloor L = 1 / (3 * L) := by
  have hL0 : 0 < L := by linarith
  unfold KogutSusskindBridge.transverseFloor
  rw [KogutSusskindBridge.massSq_four]
  have hle : (1 / 9) / L ^ 2 ≤ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hL0)]
    nlinarith
  rw [min_eq_right hle,
    show (1 / 9 : ℝ) / L ^ 2 = (1 / (3 * L)) ^ 2 by field_simp; ring]
  exact Real.sqrt_sq (by positivity)

/-! ### 6.1 Unicidad de `d = 4` desde `Ad`, `ℝ⁴` continuo infinito e identificación `a = L` -/

/-- **Unicidad de la dimensión mínima `d = 4` proveniente de `Ad`:**
tanto el defecto de Gram de `Ad`, como el cuanto dimensional `DimensionalQuantum.dimQuantum`,
como la familia de Clifford de Dirac determinan de manera única `d = 4`, la misma dimensión que
indexa `Spacetime := EuclideanSpace ℝ (Fin 4)` y `TransportPosition.Hd 4`. -/
theorem unique_d_from_Ad :
    (∀ d : ℕ, IsLeast (Set.ofPred fun k : ℕ => 2 ≤ k ∧ 0 < GramStep.defectGram k) d → d = 4) ∧
    (∀ d : ℕ, IsLeast (Set.ofPred fun k : ℕ => 2 ≤ k ∧ 0 < DimensionalQuantum.dimQuantum k) d →
      d = 4) ∧
    (∀ d : ℕ, IsLeast (Set.ofPred fun n : ℕ => n ≠ 0 ∧
      ∃ γ : Fin 1 ⊕ Fin 3 → Matrix (Fin n) (Fin n) ℂ, Fermion.Dirac.IsCliffordFamily γ) d →
      d = 4) ∧
    (∀ d : ℕ, IsLeast (Set.ofPred fun k : ℕ => 2 ≤ k ∧ 0 < GramStep.defectGram k) d →
      d = Module.finrank ℝ KogutSusskindBridge.Spacetime ∧
      d = Module.finrank ℂ (TransportPosition.Hd 4) ∧
      TransportPosition.Ad d = (SimpleGraph.pathGraph d).adjMatrix ℂ) := by
  obtain ⟨hAd, ⟨-, hHd, hSp, -⟩, -, -, hG, hQ, hC, -⟩ := ad_mathlib_necessary_for_R4
  refine ⟨fun d hd => hd.unique hG,
    fun d hd => hd.unique hQ,
    fun d hd => hd.unique hC,
    fun d hd => ?_⟩
  have hd4 : d = 4 := hd.unique hG
  subst hd4
  exact ⟨hSp.symm, hHd.symm, hAd⟩

/-- `Spacetime := EuclideanSpace ℝ (Fin 4)` es continuo (conexo y conexo por caminos) e infinito
en `d = 4`, y el soporte espacial `LatticeFiberDirac.Site = ℤ³ × ZMod 3` ya es infinito. -/
theorem spacetime_continuous_infinite :
    Infinite KogutSusskindBridge.Spacetime ∧
    ConnectedSpace KogutSusskindBridge.Spacetime ∧
    PathConnectedSpace KogutSusskindBridge.Spacetime ∧
    Module.finrank ℝ KogutSusskindBridge.Spacetime = 4 ∧
    Infinite LatticeFiberDirac.Site :=
  ⟨inferInstance, inferInstance, inferInstance, spacetime_finrank_eq_four, inferInstance⟩

/-- **Invariancia de escala de `ℝ⁴` continuo infinito:** para todo `a > 0`, la dilatación `a • ·`
es simultáneamente equivalencia lineal y homeomorfismo sobreyectivo de `Spacetime`, preserva el
cono futuro y reescala la cáscara de gap por `a`. -/
theorem spacetime_scale_invariance {a : ℝ} (ha : 0 < a) :
    Nonempty (KogutSusskindBridge.Spacetime ≃ₗ[ℝ] KogutSusskindBridge.Spacetime) ∧
    Nonempty (KogutSusskindBridge.Spacetime ≃ₜ KogutSusskindBridge.Spacetime) ∧
    Set.range (fun p : KogutSusskindBridge.Spacetime => a • p) = Set.univ ∧
    (∀ p : KogutSusskindBridge.Spacetime,
      KogutSusskindBridge.time (a • p) = a * KogutSusskindBridge.time p) ∧
    (∀ p : KogutSusskindBridge.Spacetime,
      a • p ∈ KogutSusskindBridge.forwardCone ↔ p ∈ KogutSusskindBridge.forwardCone) ∧
    (∀ (Δ : ℝ) (p : KogutSusskindBridge.Spacetime),
      a • p ∈ KogutSusskindBridge.spectralGapShell (a * Δ) ↔
        p ∈ KogutSusskindBridge.spectralGapShell Δ) := by
  have htime : ∀ p : KogutSusskindBridge.Spacetime,
      KogutSusskindBridge.time (a • p) = a * KogutSusskindBridge.time p := fun p => rfl
  have hspat : ∀ p : KogutSusskindBridge.Spacetime,
      KogutSusskindBridge.spatialNormSq (a • p) = a ^ 2 * KogutSusskindBridge.spatialNormSq p := by
    intro p
    simp [KogutSusskindBridge.spatialNormSq]
    ring
  have hcone : ∀ p : KogutSusskindBridge.Spacetime,
      a • p ∈ KogutSusskindBridge.forwardCone ↔ p ∈ KogutSusskindBridge.forwardCone := by
    intro p
    simp only [KogutSusskindBridge.forwardCone, Set.mem_ofPred_eq, hspat, htime, mul_pow]
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    exact and_congr (mul_le_mul_iff_right₀ ha2) (mul_nonneg_iff_of_pos_left ha)
  refine ⟨⟨LinearEquiv.smulOfNeZero ℝ KogutSusskindBridge.Spacetime a ha.ne'⟩,
    ⟨Homeomorph.smulOfNeZero a ha.ne'⟩,
    (Homeomorph.smulOfNeZero a ha.ne').surjective.range_eq,
    htime, hcone, fun Δ p => ?_⟩
  simp only [KogutSusskindBridge.spectralGapShell, Set.mem_ofPred_eq, hcone, htime]
  exact and_congr_right fun _ =>
    and_congr (mul_pos_iff_of_pos_left ha) (mul_lt_mul_iff_right₀ ha)

/-- **Invariancia de escala del cuanto de `Ad 4` en la cadena abierta de amarre fuerte:**
para cualquier `T.a > 0`, si `T.t ≠ 0` y `T.N = 4`, la razón de incertidumbre y el cuanto
dimensional coinciden exactamente con `Gnomon.CoherenceConstant 4` y
`DimensionalQuantum.dimQuantum 4`, independientes del espaciado `a`. -/
theorem tightBinding_d4_scale_invariant (T : TightBindingChain) (ht : T.t ≠ 0) (hN : T.N = 4) :
    T.uncertaintyRatio ^ 2 = Gnomon.CoherenceConstantSq 4 ∧
    T.uncertaintyRatio = Gnomon.CoherenceConstant 4 ∧
    T.dimQuantum = DimensionalQuantum.dimQuantum 4 ∧
    0 < T.dimQuantum ∧
    (∀ m n : Fin T.N,
      ⟪(|m⟩ : T.HilbertSpace), T.openHamiltonian |n⟩⟫_ℂ =
        (T.E0 : ℂ) * (1 : Matrix (Fin T.N) (Fin T.N) ℂ) m n -
          (T.t : ℂ) * TransportPosition.Ad T.N m n) := by
  have hsq : T.uncertaintyRatio ^ 2 = Gnomon.CoherenceConstantSq 4 := by
    rw [T.uncertaintyRatio_sq_of_N_eq_four ht hN, Gnomon.CoherenceConstantSq_four_eq]
  have hratio : T.uncertaintyRatio = Gnomon.CoherenceConstant 4 := by
    have hnn : 0 ≤ T.uncertaintyRatio := zero_le_one.trans (T.one_le_uncertaintyRatio ht (by omega))
    unfold Gnomon.CoherenceConstant
    rw [← hsq, Real.sqrt_sq hnn]
  have hq : T.dimQuantum = DimensionalQuantum.dimQuantum 4 := by
    unfold TightBindingChain.dimQuantum DimensionalQuantum.dimQuantum Gnomon.geometricGap
    rw [hratio]
  exact ⟨hsq, hratio, hq, T.dimQuantum_pos ht (by omega), openTightBinding_matrix_uses_Ad T⟩

/-- **Resolución de `transverseFloor` bajo `a = L → 0⁺`:** en el régimen `0 < a ≤ 2/3` el piso
transversal satura exactamente en `1 / 2`, por lo que `transverseFloor L → 1 / 2` cuando
`L → 0⁺`. -/
theorem transverseFloor_a_eq_L_nhdsGT_zero :
    (∀ {a L : ℝ}, a = L → 0 < a → a ≤ 2 / 3 → KogutSusskindBridge.transverseFloor L = 1 / 2) ∧
    Tendsto KogutSusskindBridge.transverseFloor (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  refine ⟨fun hEq ha0 ha => hEq ▸ transverseFloor_eq_half_of_le ha0 ha, ?_⟩
  refine (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 2 / 3)] with L hL
  exact (transverseFloor_eq_half_of_le hL.1 hL.2).symm

/-- **Identificación `a = L` a escala fija sobre `ℝ⁴` continuo infinito:** si `T.N = 4` y
`T.a = L`, la misma dimensión `T.N = 4` proviene de manera única de `Ad`, el cuanto de `Ad 4`
es invariante ante la escala `L`, `ℝ⁴` es continuo infinito e invariante bajo `L • ·`, y para
`L ≤ 2/3` el piso transversal satura en `1 / 2`. -/
theorem a_eq_L_fixed_scale_R4 (T : TightBindingChain) (ht : T.t ≠ 0) (hN : T.N = 4)
    {L : ℝ} (haL : T.a = L) :
    (T.a = L ∧ 0 < KogutSusskindBridge.transverseFloor L ∧
      (L ≤ 2 / 3 → KogutSusskindBridge.transverseFloor L = 1 / 2)) ∧
    (Module.finrank ℝ KogutSusskindBridge.Spacetime = T.N ∧
      TransportPosition.Ad T.N = (SimpleGraph.pathGraph T.N).adjMatrix ℂ ∧
      (∀ d : ℕ, IsLeast (Set.ofPred fun k : ℕ => 2 ≤ k ∧ 0 < GramStep.defectGram k) d →
        d = T.N)) ∧
    (T.uncertaintyRatio = Gnomon.CoherenceConstant 4 ∧
      T.dimQuantum = DimensionalQuantum.dimQuantum 4 ∧
      0 < T.dimQuantum ∧
      KogutSusskindBridge.massSq T.N = 1 / 9) ∧
    (Infinite KogutSusskindBridge.Spacetime ∧
      ConnectedSpace KogutSusskindBridge.Spacetime ∧
      Set.range (fun p : KogutSusskindBridge.Spacetime => L • p) = Set.univ ∧
      (∀ p : KogutSusskindBridge.Spacetime,
        L • p ∈ KogutSusskindBridge.forwardCone ↔ p ∈ KogutSusskindBridge.forwardCone)) := by
  have hL : 0 < L := haL ▸ T.a_pos
  obtain ⟨huniqG, -, -, -⟩ := unique_d_from_Ad
  obtain ⟨-, hratio, hq, hqpos, -⟩ := tightBinding_d4_scale_invariant T ht hN
  obtain ⟨-, -, hrange, -, hcone, -⟩ := spacetime_scale_invariance hL
  refine ⟨⟨haL, KogutSusskindBridge.transverseFloor_pos L hL,
      fun hle => transverseFloor_eq_half_of_le hL hle⟩,
    ⟨by rw [hN, spacetime_finrank_eq_four], Ad_eq_mathlib_pathGraph_adjMatrix T.N,
      fun d hd => by rw [hN]; exact huniqG d hd⟩,
    ⟨hratio, hq, hqpos, by rw [hN, KogutSusskindBridge.massSq_four]⟩,
    ⟨inferInstance, inferInstance, hrange, hcone⟩⟩

/-! ### 6.2 Ley de área de Wilson uniforme en el volumen (`Z2WilsonAreaLaw`) -/

open Classical in
/-- **Ley de área de Wilson uniforme en cualquier caja cúbica `A × B × C`** (con grado local
`Δ ≤ 12` descargado por el teorema `Z2WilsonAreaLaw.adj_degree_le_twelve`, sin cota alguna sobre
el volumen `A × B × C`). -/
theorem wilson_area_law_uniform_in_volume (A B C R T_loop : ℕ) (hR : R ≤ A) (hT : T_loop ≤ B)
    (hRpos : 0 < R) (k₀ : Fin (C + 1)) {β t' a_kp : ℝ} (hβ : 0 < β) (htt' : Real.tanh β < t')
    (ha : 0 ≤ a_kp) (hta : t' * (1 + a_kp) ^ 12 ≤ a_kp) :
    let σ := KogutSusskindBridge.stringTension (Real.tanh β) t'
    0 < σ ∧
    0 < KogutSusskindBridge.glueballGap σ R ∧
    Z2WilsonAreaLaw.wilsonExpect (Z2WilsonAreaLaw.cinc A B C) β
        (Z2WilsonAreaLaw.rect A B C R T_loop k₀) ≤
      Real.exp (-(σ * ((R * T_loop : ℕ) : ℝ))) *
        (1 + a_kp) ^ (Finset.univ.filter
          (Z2WilsonAreaLaw.IsSeed (Z2WilsonAreaLaw.cinc A B C)
            (Z2WilsonAreaLaw.boundary (Z2WilsonAreaLaw.cinc A B C)
              (Z2WilsonAreaLaw.rect A B C R T_loop k₀)))).card := by
  intro σ
  have ht : 0 < Real.tanh β := Z2WilsonAreaLaw.tanh_pos_of_pos hβ
  have hσ : 0 < σ := KogutSusskindBridge.stringTension_pos ht htt'
  exact ⟨hσ, KogutSusskindBridge.glueballGap_pos hσ hRpos,
    Z2WilsonAreaLaw.cube_wilson_area_law_exp A B C R T_loop hR hT k₀ hβ htt' ha hta⟩

open Classical in
/-- **Instancia canónica constructiva** (`t' = 1 / 2 ^ 12`, `a = 1`): válida para toda caja
`A × B × C` y todo `β > 0` con `Real.tanh β < 1 / 2 ^ 12`. -/
theorem wilson_area_law_canonical_strong_coupling (A B C R T_loop : ℕ) (hR : R ≤ A)
    (hT : T_loop ≤ B) (hRpos : 0 < R) (k₀ : Fin (C + 1)) {β : ℝ} (hβ : 0 < β)
    (hsmall : Real.tanh β < 1 / (2 : ℝ) ^ 12) :
    let σ := KogutSusskindBridge.stringTension (Real.tanh β) (1 / (2 : ℝ) ^ 12)
    0 < σ ∧
    0 < KogutSusskindBridge.glueballGap σ R ∧
    Z2WilsonAreaLaw.wilsonExpect (Z2WilsonAreaLaw.cinc A B C) β
        (Z2WilsonAreaLaw.rect A B C R T_loop k₀) ≤
      Real.exp (-(σ * ((R * T_loop : ℕ) : ℝ))) *
        (2 : ℝ) ^ (Finset.univ.filter
          (Z2WilsonAreaLaw.IsSeed (Z2WilsonAreaLaw.cinc A B C)
            (Z2WilsonAreaLaw.boundary (Z2WilsonAreaLaw.cinc A B C)
              (Z2WilsonAreaLaw.rect A B C R T_loop k₀)))).card := by
  intro σ
  have ht : 0 < Real.tanh β := Z2WilsonAreaLaw.tanh_pos_of_pos hβ
  have hσ : 0 < σ := KogutSusskindBridge.stringTension_pos ht hsmall
  exact ⟨hσ, KogutSusskindBridge.glueballGap_pos hσ hRpos,
    Z2WilsonAreaLaw.cube_wilson_area_law_canonical A B C R T_loop hR hT k₀ hβ hsmall⟩

/-- Exportación directa del puente espectral del Hamiltoniano de transferencia
`H = -(1 / aLat) log T` desde la ley de área de Wilson. -/
theorem transfer_hamiltonian_gap_from_area_law {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) (hPSD : ∀ i : Fin n, 0 ≤ hT.eigenvalues i)
    {aLat μ0 t t' a C : ℝ} (haLat : 0 < aLat) (hμ0 : 0 < μ0)
    (ht : 0 < t) (htt' : t < t') (ha : 0 ≤ a) (hC : 0 ≤ C) (R : ℕ)
    (x : Fin n → ℝ) (j : Fin n) (hj : Z2WilsonAreaLaw.coeff hT j x ≠ 0)
    (hμj_pos : 0 < hT.eigenvalues j)
    (h_decay : ∀ k : ℕ, dotProduct x (Matrix.mulVec (T ^ k) x) ≤
      C * ((t / t') ^ R * (1 + a) ^ 8) ^ k * (μ0 ^ k * dotProduct x x)) :
    ((R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a)) / aLat ≤
      Z2WilsonAreaLaw.transferEnergy aLat (hT.eigenvalues j) -
        Z2WilsonAreaLaw.transferEnergy aLat μ0 :=
  Z2WilsonAreaLaw.transferHamiltonian_gap_of_wilson hT hPSD haLat hμ0 ht htt' ha hC R x j hj
    hμj_pos h_decay

/-! ### 6.3 Sutura de fibra uniforme en todo `d ≥ 3` (`FibreSurgery`) -/

/-- Monotonía estricta de `NS3ToStaggeredGap4.massSq` para todo `d ≥ 4`. -/
theorem fibreMassSq_strictMonoOn :
    StrictMonoOn NS3ToStaggeredGap4.massSq (Set.ofPred fun d : ℕ => 4 ≤ d) := by
  intro a ha b hb hab
  have h := Gnomon.CoherenceConstantSq_strictMonoOn_ge_four ha hb hab
  unfold NS3ToStaggeredGap4.massSq
  linarith

/-- Mínimo uniforme en `d = 4` para todo `d ≥ 4`. -/
theorem fibreMassSq_four_le {d : ℕ} (hd : 4 ≤ d) :
    NS3ToStaggeredGap4.massSq 4 ≤ NS3ToStaggeredGap4.massSq d :=
  fibreMassSq_strictMonoOn.monotoneOn (by simp) (by simpa using hd) hd

/-- Cota superior universal de Szegő: `massSq d < π² / 3 - 3` para todo `d ≥ 4`. -/
theorem fibreMassSq_lt_szego {d : ℕ} (hd : 4 ≤ d) :
    NS3ToStaggeredGap4.massSq d < Real.pi ^ 2 / 3 - 3 := by
  have h1 := Gnomon.CoherenceConstant_lt_CoherenceConstantInf d hd
  have h0 : 0 ≤ Gnomon.CoherenceConstant d := Real.sqrt_nonneg _
  have h2 : Gnomon.CoherenceConstant d ^ 2 < Gnomon.CoherenceConstantInf ^ 2 := by nlinarith
  have hsq : Gnomon.CoherenceConstantSq d = Gnomon.CoherenceConstant d ^ 2 := by
    unfold Gnomon.CoherenceConstant
    rw [Real.sq_sqrt]
    linarith [Gnomon.one_lt_CoherenceConstantSq d hd]
  have hinf : Gnomon.CoherenceConstantInf ^ 2 = Real.pi ^ 2 / 3 - 2 := by
    unfold Gnomon.CoherenceConstantInf
    rw [Real.sq_sqrt]
    nlinarith [Real.pi_gt_three]
  unfold NS3ToStaggeredGap4.massSq
  rw [hsq]
  linarith

/-- Cancelación exacta de `(d - 1)²` bajo la relación de escala `a = L / (d - 1)`:
`defectGram d / (L / (d - 1))² = massSq d / L²`. -/
theorem defectGram_div_step_sq {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL : L ≠ 0) :
    GramStep.defectGram d / (L / ((d : ℝ) - 1)) ^ 2 = NS3ToStaggeredGap4.massSq d / L ^ 2 := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [GramStep.gramStep_gram hd]
  unfold NS3ToStaggeredGap4.massSq
  field_simp

/-- Masa de fibra suturada: `1 / 4` en el anillo `d = 3` y `massSq d / L²` para `d ≥ 4`. -/
def fibreMassFn (L : ℝ) (d : ℕ) : ℝ :=
  if d = 3 then 1 / 4 else NS3ToStaggeredGap4.massSq d / L ^ 2

/-- Piso transversal de la fibra suturada `√(min (1/4) (massSq 4 / L²))`. -/
def fibreTransverseFloor (L : ℝ) : ℝ :=
  Real.sqrt (min (1 / 4) (NS3ToStaggeredGap4.massSq 4 / L ^ 2))

/-- **Sutura uniforme en todo `d ≥ 3`**: `min (1/4) (massSq 4 / L²)` es positivo y acota por
debajo a `fibreMassFn L d` para toda dimensión `d ≥ 3`. -/
theorem fibreMassFn_floor_uniform_in_d {L : ℝ} (hL : 0 < L) {d : ℕ} (hd : 3 ≤ d) :
    0 < min (1 / 4) (NS3ToStaggeredGap4.massSq 4 / L ^ 2) ∧
    min (1 / 4) (NS3ToStaggeredGap4.massSq 4 / L ^ 2) ≤ fibreMassFn L d := by
  constructor
  · exact lt_min (by norm_num) (div_pos NS3ToStaggeredGap4.massSq_four_pos (sq_pos_of_pos hL))
  · by_cases h3 : d = 3
    · simp only [fibreMassFn, h3, ↓reduceIte]
      exact min_le_left _ _
    · simp only [fibreMassFn, h3, ↓reduceIte]
      have h4 : 4 ≤ d := by omega
      exact (min_le_right _ _).trans
        (div_le_div_of_nonneg_right (fibreMassSq_four_le h4) (sq_pos_of_pos hL).le)

theorem fibreTransverseFloor_pos {L : ℝ} (hL : 0 < L) : 0 < fibreTransverseFloor L :=
  Real.sqrt_pos.mpr
    (lt_min (by norm_num) (div_pos NS3ToStaggeredGap4.massSq_four_pos (sq_pos_of_pos hL)))

/-- En el límite `a = L → 0⁺`, el piso de fibra suturada `fibreTransverseFloor` satura
exactamente en `1 / 2`. -/
theorem fibreTransverseFloor_a_eq_L_nhdsGT_zero :
    Tendsto fibreTransverseFloor (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hpos : 0 < 2 * Real.sqrt (NS3ToStaggeredGap4.massSq 4) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr NS3ToStaggeredGap4.massSq_four_pos)
  refine (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hpos] with L hL
  unfold fibreTransverseFloor
  have hsq : L ^ 2 ≤ 4 * NS3ToStaggeredGap4.massSq 4 := by
    have hs := Real.sq_sqrt NS3ToStaggeredGap4.massSq_four_pos.le
    nlinarith [hL.1, hL.2]
  have hle : (1 / 4 : ℝ) ≤ NS3ToStaggeredGap4.massSq 4 / L ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hL.1)]
    linarith
  rw [min_eq_left hle, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### 6.4 Teorema maestro final unificado (sin estructuras de hipótesis externas) -/

open Classical in
/-- **Teorema maestro final unificado (`d = 4`, `Ad`, ley de área de Wilson uniforme en `A × B × C`,
sutura de fibra uniforme en `d ≥ 3`, `ℝ⁴` continuo infinito e identificación `a = L`)**:
sin estructuras de hipótesis externas ni parámetro `σ` libre (`σ := stringTension (tanh β) t'`),
reúne en un solo enunciado puro:
1. Ley de área de Wilson uniforme en cualquier caja cúbica `A × B × C` (`Δ ≤ 12` descargado por
   `Z2WilsonAreaLaw.adj_degree_le_twelve`), con `σ > 0` y `glueballGap σ R > 0`.
2. Unicidad de `d = 4` desde `Ad` (`Ad 4 = (pathGraph 4).adjMatrix ℂ`, `finrank ℝ Spacetime = 4 = T.N`,
   `T.dimQuantum = DimensionalQuantum.dimQuantum 4 > 0`) y sutura de fibra uniforme en todo `d ≥ 3`.
3. `ℝ⁴` continuo infinito e invariante bajo `L • ·` (`a = L > 0`) y saturación UV
   `transverseFloor → 1 / 2` y `fibreTransverseFloor → 1 / 2` en `L → 0⁺`.
4. Puente maestro de los cuatro sectores (`unifiedMasterGap ks L σ R y v > 0`) incluyendo
   amarre fuerte, recuperación libre, Yukawa escalonado exacto `2 |y v|` (par electrón/positrón
   porque `T.N = 4`), Kogut–Susskind (`spectral_gap` + cuantización `≥ 1`), costura dinámica
   `CoupledSpace` (hermiticidad, cota fermiónica, piso gauge-excitado) y Dirac transversal en
   `ℤ³ × ZMod 3`.
5. Brecha espectral en `ℝ⁴`: `HasSpectralMassGap (coupledSpectralMeasure ks L σ R proj)
   (totalUnifiedGap ks L σ R)`. -/
theorem unified_wilson_area_law_d4_master_theorem
    {ι δ G : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
    [Group G] [Fintype G] [DecidableEq G] {n m : ℕ}
    {H_qft : Type*} [NormedAddCommGroup H_qft] [InnerProductSpace ℂ H_qft]
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (τ : δ → ι ≃ ι) (R_plaq : Finset (ι × δ × δ))
    (A B C R T_loop : ℕ) (hRA : R ≤ A) (hTB : T_loop ≤ B) (hRpos : 0 < R) (k₀ : Fin (C + 1))
    {lE lB L β t' a_kp y v : ℝ}
    (hE : 0 < lE) (hB : 0 ≤ lB) (hsmallKS : lB * (2 * (n : ℝ) * (R_plaq.card : ℝ)) < lE)
    (hm : Module.finrank ℂ (EH ι δ G) = m)
    (hL : 0 < L) (hβ : 0 < β) (htt' : Real.tanh β < t') (ha_kp : 0 ≤ a_kp)
    (hta : t' * (1 + a_kp) ^ 12 ≤ a_kp)
    (hy : y ≠ 0) (hv : v ≠ 0)
    (T : TightBindingChain) (htT : T.t ≠ 0) (hTN4 : T.N = 4) (haL : T.a = L)
    (peierls : Conf ι δ G → Fin T.N → ℂ)
    (Uy : DiracGapGaugeInvariant.PureU1GaugeLink LatticeFiberDirac.τy)
    (Uz : DiracGapGaugeInvariant.PureU1GaugeLink LatticeFiberDirac.τz)
    (proj : { s : Set KogutSusskindBridge.Spacetime //
        s ⊆ KogutSusskindBridge.coupledPhysicalSpectrum
          ⟨lE, lB, n, R_plaq.card, hE, hB, hsmallKS⟩ L
          (KogutSusskindBridge.stringTension (Real.tanh β) t') R } → (H_qft →L[ℂ] H_qft)) :
    let ks : KogutSusskindBridge.KogutSusskindParams := ⟨lE, lB, n, R_plaq.card, hE, hB, hsmallKS⟩
    let σ := KogutSusskindBridge.stringTension (Real.tanh β) t'
    let Δ := unifiedMasterGap ks L σ R y v
    -- 1. Ley de área de Wilson uniforme en cualquier caja A × B × C (Δ ≤ 12)
    (0 < σ ∧
      0 < KogutSusskindBridge.glueballGap σ R ∧
      Z2WilsonAreaLaw.wilsonExpect (Z2WilsonAreaLaw.cinc A B C) β
          (Z2WilsonAreaLaw.rect A B C R T_loop k₀) ≤
        Real.exp (-(σ * ((R * T_loop : ℕ) : ℝ))) *
          (1 + a_kp) ^ (Finset.univ.filter
            (Z2WilsonAreaLaw.IsSeed (Z2WilsonAreaLaw.cinc A B C)
              (Z2WilsonAreaLaw.boundary (Z2WilsonAreaLaw.cinc A B C)
                (Z2WilsonAreaLaw.rect A B C R T_loop k₀)))).card) ∧
    -- 2. Unicidad de d = 4 desde Ad y sutura de fibra uniforme en todo d ≥ 3
    ((TransportPosition.Ad 4 = (SimpleGraph.pathGraph 4).adjMatrix ℂ ∧
        (∀ d : ℕ, IsLeast (Set.ofPred fun k : ℕ => 2 ≤ k ∧ 0 < GramStep.defectGram k) d →
          d = 4) ∧
        Module.finrank ℝ KogutSusskindBridge.Spacetime = T.N ∧
        T.dimQuantum = DimensionalQuantum.dimQuantum 4 ∧
        0 < T.dimQuantum) ∧
      (∀ d : ℕ, 3 ≤ d →
        0 < min (1 / 4) (NS3ToStaggeredGap4.massSq 4 / L ^ 2) ∧
        min (1 / 4) (NS3ToStaggeredGap4.massSq 4 / L ^ 2) ≤ fibreMassFn L d)) ∧
    -- 3. ℝ⁴ continuo infinito, invariancia bajo a = L y saturación UV en L → 0⁺
    (Infinite KogutSusskindBridge.Spacetime ∧
      ConnectedSpace KogutSusskindBridge.Spacetime ∧
      Set.range (fun p : KogutSusskindBridge.Spacetime => L • p) = Set.univ ∧
      (∀ p : KogutSusskindBridge.Spacetime,
        L • p ∈ KogutSusskindBridge.forwardCone ↔ p ∈ KogutSusskindBridge.forwardCone) ∧
      Tendsto KogutSusskindBridge.transverseFloor (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      Tendsto fibreTransverseFloor (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      Infinite LatticeFiberDirac.Site) ∧
    -- 4. Puente de los cuatro sectores + par electrón/positrón exacto (T.N = 4)
    (0 < Δ ∧
      (∀ E : ℂ, Module.End.HasEigenvalue T.hamiltonian E ↔
        ∃ k : T.QuantaWaveNumber, E = (T.energyEigenvalue k : ℂ)) ∧
      (SquatterManUnifiedChain.electronState T ≠ 0 ∧
        SquatterManUnifiedChain.positronState T ≠ 0 ∧
        ‖((T.E0 + y * v : ℝ) : ℂ) - ((T.E0 - y * v : ℝ) : ℂ)‖ =
          2 * SquatterManUnifiedChain.yukawaMass y v) ∧
      (∃ i0 : Fin m,
        (HE_isSymmetric (ρ := ρ) (τ := τ) (R := R_plaq) (lE := lE) (lB := lB)).eigenvalues hm i0
          ≤ lB * (2 * (n : ℝ) * (R_plaq.card : ℝ)) ∧
        ∀ i, i ≠ i0 →
          Δ ≤ (HE_isSymmetric (ρ := ρ) (τ := τ) (R := R_plaq) (lE := lE) (lB := lB)).eigenvalues
            hm i) ∧
      (coupledHamiltonian ρ τ R_plaq lE lB T peierls y v).IsSymmetric ∧
      (∀ Φ : CoupledSpace ι δ G T,
        Δ * ‖Φ‖ ≤ ‖coupledMatterOp T peierls y v Φ - (T.E0 : ℂ) • Φ‖) ∧
      (∀ χ : LatticeFiberDirac.H,
        Δ * ‖χ‖ ≤ ‖(DiracGapGaugeInvariant.A_u1 Uy.toU1GaugeLink Uz.toU1GaugeLink +
          LatticeFiberDirac.Mw) χ‖)) ∧
    -- 5. Brecha espectral en ℝ⁴
    KogutSusskindBridge.HasSpectralMassGap
      (KogutSusskindBridge.coupledSpectralMeasure ks L σ R proj)
      (KogutSusskindBridge.totalUnifiedGap ks L σ R) := by
  intro ks σ Δ
  have ht_pos : 0 < Real.tanh β := Z2WilsonAreaLaw.tanh_pos_of_pos hβ
  have hσ_pos : 0 < σ := KogutSusskindBridge.stringTension_pos ht_pos htt'
  have hTN_even : Even T.N := ⟨2, by omega⟩
  have hTN_dvd4 : 4 ∣ T.N := ⟨1, by omega⟩
  have hw := wilson_area_law_uniform_in_volume A B C R T_loop hRA hTB hRpos k₀ hβ htt' ha_kp hta
  obtain ⟨huniqG, -, -, -⟩ := unique_d_from_Ad
  obtain ⟨-, hsp_ad, hq_pkg, hR4_pkg⟩ := a_eq_L_fixed_scale_R4 T htT hTN4 haL
  obtain ⟨hΔpos, ⟨hTB_iff, -⟩, ⟨hKS_spec, -, -⟩, ⟨hCH_symm, -, hCM_gap, -⟩, ⟨hDirac, -⟩⟩ :=
    unified_four_sector_master_bridge ρ τ R_plaq hE hB hsmallKS hm hL
      ht_pos htt' hRpos hy hv T hTN_even peierls Uy Uz
  obtain ⟨-, -, -, -, -, ⟨he_ne, -⟩, ⟨hp_ne, -⟩, hgap_w⟩ :=
    yukawa_staggered_exact_gap T hTN_dvd4 y v
  exact ⟨hw,
    ⟨⟨Ad_eq_mathlib_pathGraph_adjMatrix 4, huniqG, hsp_ad.1, hq_pkg.2.1, hq_pkg.2.2.1⟩,
      fun d hd => fibreMassFn_floor_uniform_in_d hL hd⟩,
    ⟨hR4_pkg.1, hR4_pkg.2.1, hR4_pkg.2.2.1, hR4_pkg.2.2.2,
      transverseFloor_a_eq_L_nhdsGT_zero.2, fibreTransverseFloor_a_eq_L_nhdsGT_zero,
      inferInstance⟩,
    ⟨hΔpos, hTB_iff, ⟨he_ne, hp_ne, hgap_w⟩, hKS_spec, hCH_symm, hCM_gap, hDirac⟩,
    KogutSusskindBridge.kogut_susskind_spectral_gap_bridge ks L hL σ hσ_pos R hRpos proj⟩

/-! ### 6.5 Cascada `d = 2 → d = 3 → d = 4` y suma `ℝ³ + L¹ = ℝ⁴` continuo infinito bajo `a = L` -/

/-- Espacio espacial continuo tridimensional `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Cuarto eje continuo `L¹ = ℝ` obtenido al abrir el círculo `S¹` bajo la identificación
`a = L`. -/
abbrev L1 := ℝ

/-- Equivalencia lineal explícita `ℝ³ × L¹ ≃ₗ[ℝ] ℝ⁴` que suma el cuarto eje `L¹` al espacio
`ℝ³` para obtener `KogutSusskindBridge.Spacetime = EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def r3AddL1EquivR4 : (R3 × L1) ≃ₗ[ℝ] KogutSusskindBridge.Spacetime where
  toFun xt := WithLp.toLp 2 (fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => (xt.1 : Fin 3 → ℝ) 0
    | ⟨1, _⟩ => (xt.1 : Fin 3 → ℝ) 1
    | ⟨2, _⟩ => (xt.1 : Fin 3 → ℝ) 2
    | ⟨3, _⟩ => xt.2)
  invFun p :=
    (WithLp.toLp 2 (fun j : Fin 3 =>
      match j with
      | ⟨0, _⟩ => (p : Fin 4 → ℝ) 0
      | ⟨1, _⟩ => (p : Fin 4 → ℝ) 1
      | ⟨2, _⟩ => (p : Fin 4 → ℝ) 2),
     (p : Fin 4 → ℝ) 3)
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c x := by
    ext i
    fin_cases i <;> rfl
  left_inv xt := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  right_inv p := by
    ext i
    fin_cases i <;> rfl

/-- Homeomorfismo explícito `ℝ³ × L¹ ≃ₜ ℝ⁴`: la suma de `ℝ³` con el cuarto eje `L¹ = ℝ`
reproduce exactamente la topología continua de `Spacetime = ℝ⁴`. -/
noncomputable def r3AddL1HomeoR4 : (R3 × L1) ≃ₜ KogutSusskindBridge.Spacetime :=
  r3AddL1EquivR4.toContinuousLinearEquiv.toHomeomorph

theorem r3AddL1EquivR4_time (x : R3) (t : L1) :
    KogutSusskindBridge.time (r3AddL1EquivR4 (x, t)) = t := rfl

theorem r3AddL1EquivR4_spatialNormSq (x : R3) (t : L1) :
    KogutSusskindBridge.spatialNormSq (r3AddL1EquivR4 (x, t)) =
      ((x : Fin 3 → ℝ) 0) ^ 2 + ((x : Fin 3 → ℝ) 1) ^ 2 + ((x : Fin 3 → ℝ) 2) ^ 2 := rfl

/-- **Cascada `d = 2 → d = 3 → d = 4` y `ℝ³ + L¹ = ℝ⁴` continuo infinito bajo `a = L`:**
1. En `d = 2` y `d = 3`, el defecto de saturación se anula (`defectGram 2 = 0`, `defectGram 3 = 0`,
   `dimQuantum 2 = 0`, `dimQuantum 3 = 0`): son los límites de saturación `C_N = 1`.
2. Al pasar a `d = 4` (el cuarto `Ad`, mínimo entero `≥ 2` con defecto positivo y mínimo tamaño de
   Clifford de Dirac), se abre `defectGram 4 > 0`, `dimQuantum 4 > 0` y `massSq 4 = 1 / 9 > 0`.
3. La suma `ℝ³ × L¹` (donde `S¹` se abre en el cuarto eje continuo `L¹ = ℝ` con `a = L`) es
   linealmente equivalente y homeomorfa a `Spacetime = ℝ⁴` continuo infinito (`Infinite`,
   `ConnectedSpace`, `PathConnectedSpace`, `finrank ℝ = 4`), invariante bajo `L • ·`.
4. Para **todo** `a = L > 0` (al irse `L` hacia el régimen continuo infinito o en el límite UV
   `L → 0⁺`), el cuanto dimensional `T.dimQuantum = dimQuantum 4 > 0`, `σ > 0`, `glueballGap σ R > 0`
   (uniforme en cualquier caja `A × B × C`) y `kogutSusskindGap ks > 0` permanecen intactos, y
   `HasSpectralMassGap (coupledSpectralMeasure ks L σ R proj) (totalUnifiedGap ks L σ R)` se
   sostiene en `ℝ⁴` continuo infinito. -/
theorem d2_d3_to_d4_R3_plus_L1_eq_R4_continuum
    {H_qft : Type*} [NormedAddCommGroup H_qft] [InnerProductSpace ℂ H_qft]
    (ks : KogutSusskindBridge.KogutSusskindParams)
    (T : TightBindingChain) (htT : T.t ≠ 0) (hTN4 : T.N = 4)
    {L β t' : ℝ} (hL : 0 < L) (haL : T.a = L) (hβ : 0 < β) (htt' : Real.tanh β < t')
    (R : ℕ) (hRpos : 0 < R)
    (proj : { s : Set KogutSusskindBridge.Spacetime //
        s ⊆ KogutSusskindBridge.coupledPhysicalSpectrum ks L
          (KogutSusskindBridge.stringTension (Real.tanh β) t') R } → (H_qft →L[ℂ] H_qft)) :
    let σ := KogutSusskindBridge.stringTension (Real.tanh β) t'
    -- 1. Cascada d = 2 -> d = 3 (saturación) -> d = 4 (cuarto Ad abierto)
    ((GramStep.defectGram 2 = 0 ∧ GramStep.defectGram 3 = 0 ∧
        DimensionalQuantum.dimQuantum 2 = 0 ∧ DimensionalQuantum.dimQuantum 3 = 0) ∧
      (0 < GramStep.defectGram 4 ∧ 0 < DimensionalQuantum.dimQuantum 4 ∧
        KogutSusskindBridge.massSq 4 = 1 / 9 ∧
        IsLeast (Set.ofPred fun d : ℕ => 2 ≤ d ∧ 0 < GramStep.defectGram d) 4)) ∧
    -- 2. Suma geométrica exacta ℝ³ + L¹ = ℝ⁴ continuo infinito
    (Nonempty ((R3 × L1) ≃ₗ[ℝ] KogutSusskindBridge.Spacetime) ∧
      Nonempty ((R3 × L1) ≃ₜ KogutSusskindBridge.Spacetime) ∧
      Infinite R3 ∧ Infinite L1 ∧
      Infinite KogutSusskindBridge.Spacetime ∧
      ConnectedSpace KogutSusskindBridge.Spacetime ∧
      PathConnectedSpace KogutSusskindBridge.Spacetime ∧
      Module.finrank ℝ KogutSusskindBridge.Spacetime = 4 ∧
      (∀ (x : R3) (t : L1), KogutSusskindBridge.time (r3AddL1EquivR4 (x, t)) = t)) ∧
    -- 3. Estabilidad bajo a = L > 0 en todo régimen (incluida escala arbitraria L)
    (T.a = L ∧
      T.uncertaintyRatio = Gnomon.CoherenceConstant 4 ∧
      T.dimQuantum = DimensionalQuantum.dimQuantum 4 ∧
      0 < T.dimQuantum ∧
      0 < KogutSusskindBridge.kogutSusskindGap ks ∧
      0 < σ ∧
      0 < KogutSusskindBridge.glueballGap σ R ∧
      Set.range (fun p : KogutSusskindBridge.Spacetime => L • p) = Set.univ ∧
      (∀ p : KogutSusskindBridge.Spacetime,
        L • p ∈ KogutSusskindBridge.forwardCone ↔ p ∈ KogutSusskindBridge.forwardCone)) ∧
    -- 4. Brecha espectral en ℝ⁴ continuo infinito
    KogutSusskindBridge.HasSpectralMassGap
      (KogutSusskindBridge.coupledSpectralMeasure ks L σ R proj)
      (KogutSusskindBridge.totalUnifiedGap ks L σ R) := by
  intro σ
  have ht_pos : 0 < Real.tanh β := Z2WilsonAreaLaw.tanh_pos_of_pos hβ
  have hσ_pos : 0 < σ := KogutSusskindBridge.stringTension_pos ht_pos htt'
  obtain ⟨-, -, -, ⟨hdef2, hdef3⟩, hleastG, -, -, ⟨hmass4, -, hdef4⟩⟩ :=
    ad_mathlib_necessary_for_R4
  obtain ⟨-, hratio, hq, hqpos, -⟩ := tightBinding_d4_scale_invariant T htT hTN4
  obtain ⟨-, -, hrange, -, hcone, -⟩ := spacetime_scale_invariance hL
  refine ⟨⟨⟨hdef2, hdef3,
      (DimensionalQuantum.dimQuantum_eq_zero_iff (d := 2) (by norm_num)).mpr (Or.inl rfl),
      (DimensionalQuantum.dimQuantum_eq_zero_iff (d := 3) (by norm_num)).mpr (Or.inr rfl)⟩,
      ⟨hdef4, DimensionalQuantum.dimQuantum_pos le_rfl, hmass4, hleastG⟩⟩,
    ⟨⟨r3AddL1EquivR4⟩, ⟨r3AddL1HomeoR4⟩, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, spacetime_finrank_eq_four,
      r3AddL1EquivR4_time⟩,
    ⟨haL, hratio, hq, hqpos, KogutSusskindBridge.kogutSusskindGap_pos ks, hσ_pos,
      KogutSusskindBridge.glueballGap_pos hσ_pos hRpos, hrange, hcone⟩,
    KogutSusskindBridge.kogut_susskind_spectral_gap_bridge ks L hL σ hσ_pos R hRpos proj⟩

/-- **Teorema cinemático de `d = 2, 3` saturados a `d ≥ 4` hasta `∞` en `ℝ⁴` continuo infinito
(sin fibra `S¹` ni hipótesis `0 < L` / `T.a = L`):**
1. En `d = 2` y `d = 3`, el espacio está saturado (`defectGram 2 = 0`, `defectGram 3 = 0`,
   `dimQuantum 2 = 0`, `dimQuantum 3 = 0`). Todo ese límite absoluto queda embebido al pasar a `ℝ⁴`.
2. Para **todo `d ≥ 4`** hasta `∞`, por el defecto intrínseco de la matriz de adyacencia `Ad d` de
   Mathlib (`(SimpleGraph.pathGraph d).adjMatrix ℂ`), el gaussiano/Gram nunca satura
   (`0 < defectGram d`, `0 < dimQuantum d`), `1 / 9 = massSq 4 ≤ massSq d < π² / 3 - 3`
   (cota inferior uniforme independiente de `L`, sin requerir fibra `S¹`), y
   `[TdOp d, PdOp d] ≠ 0`.
3. En `ℝ⁴ = ℝ³ × L¹` continuo infinito (`Module.finrank ℝ Spacetime = 4`, `Infinite`,
   `ConnectedSpace`, `PathConnectedSpace`), para **cualesquiera** operadores/pares conjugados
   `A, B : E →ₗ[ℂ] E` que no conmutan (`opCommutator A B ≠ 0`), la tensión observable
   `observableTension A B` es no nula. -/
theorem d2_d3_saturated_to_d4_inf_kinematic_gap_no_fibre
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →ₗ[ℂ] E) (hAB : SpectralExtremal.opCommutator A B ≠ 0) :
    -- 1. Saturación en d = 2, 3 (C_N = 1, sin gap intrínseco sin fibra)
    (GramStep.defectGram 2 = 0 ∧ GramStep.defectGram 3 = 0 ∧
      DimensionalQuantum.dimQuantum 2 = 0 ∧ DimensionalQuantum.dimQuantum 3 = 0) ∧
    -- 2. Para todo d ≥ 4 hasta ∞: defecto cinemático > 0, cota uniforme ≥ massSq 4 > 0 sin fibra ni L
    (∀ d : ℕ, 4 ≤ d →
      TransportPosition.Ad d = (SimpleGraph.pathGraph d).adjMatrix ℂ ∧
      0 < GramStep.defectGram d ∧
      0 < DimensionalQuantum.dimQuantum d ∧
      0 < NS3ToStaggeredGap4.massSq 4 ∧
      NS3ToStaggeredGap4.massSq 4 ≤ NS3ToStaggeredGap4.massSq d ∧
      NS3ToStaggeredGap4.massSq d < Real.pi ^ 2 / 3 - 3 ∧
      SpectralExtremal.opCommutator (TransportPosition.TdOp d) (TransportPosition.PdOp d) ≠ 0) ∧
    -- 3. ℝ⁴ = ℝ³ × L¹ continuo infinito (sin T.a = L ni 0 < L)
    (Nonempty ((R3 × L1) ≃ₗ[ℝ] KogutSusskindBridge.Spacetime) ∧
      Nonempty ((R3 × L1) ≃ₜ KogutSusskindBridge.Spacetime) ∧
      Infinite KogutSusskindBridge.Spacetime ∧
      ConnectedSpace KogutSusskindBridge.Spacetime ∧
      PathConnectedSpace KogutSusskindBridge.Spacetime ∧
      Module.finrank ℝ KogutSusskindBridge.Spacetime = 4) ∧
    -- 4. Cualesquiera pares conjugados no conmutantes A, B tienen tensión observable no nula
    SpectralExtremal.observableTension A B ≠ 0 := by
  obtain ⟨-, -, -, ⟨hdef2, hdef3⟩, -, -, -, _⟩ := ad_mathlib_necessary_for_R4
  refine ⟨⟨hdef2, hdef3,
      (DimensionalQuantum.dimQuantum_eq_zero_iff (d := 2) (by norm_num)).mpr (Or.inl rfl),
      (DimensionalQuantum.dimQuantum_eq_zero_iff (d := 3) (by norm_num)).mpr (Or.inr rfl)⟩,
    fun d hd => ?_,
    ⟨⟨r3AddL1EquivR4⟩, ⟨r3AddL1HomeoR4⟩, inferInstance, inferInstance, inferInstance,
      spacetime_finrank_eq_four⟩,
    SpectralExtremal.observableTension_ne_zero A B hAB⟩
  have hd2 : 2 ≤ d := by omega
  exact ⟨Ad_eq_mathlib_pathGraph_adjMatrix d,
    (defectGram_pos_iff hd2).mpr hd,
    (dimQuantum_pos_iff hd2).mpr hd,
    NS3ToStaggeredGap4.massSq_four_pos,
    fibreMassSq_four_le hd,
    fibreMassSq_lt_szego hd,
    TransportPosition.commutator_TdOp_PdOp_ne_zero d hd2⟩

end UnifiedGaugeYukawaTightBinding
