/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Ley de área de Wilson uniforme en el volumen y puente espectral de transferencia (`ℤ₂`)

Port puro a Mathlib (`Lean 4.38.0-rc2`, sin `sorry`, sin `axiom`, sin `set_option`) de la cadena
de `YM-By-Perelmans-surgery-method`:

1. **A. Expansión exacta de alta temperatura (`Z2AreaLaw`)**:
   `wilsonExpect inc β S₀ = highTempSum inc (Real.tanh β) (boundary inc S₀) / highTempSum inc (Real.tanh β) 0`.
2. **B. Desacoplo de polímeros (`PolymerBound`)**:
   cancelación exacta de las burbujas de vacío cerradas (`numerator_le`, `ratio_le_attached`).
3. **C. Cota arbórea / Kotecký–Preiss y ley de área uniforme (`TreeBound`, `AreaLawBound`)**:
   `rootedSum_le`, `attached_sum_le`, `area_law_uniform`.
4. **D. Caja cúbica `A × B × C`, área mínima `R * T` y grado local `Δ ≤ 12` (`AreaBound`, `AdjDegree`)**:
   `area_bound_rect` y `adj_degree_le_twelve` para todo `A B C : ℕ`.
5. **E. Ley de área de Wilson en cualquier caja cúbica `A × B × C` (`CubeAreaLaw`)**:
   `cube_wilson_area_law`, `cube_wilson_area_law_exp` y la instancia canónica constructiva
   `cube_wilson_area_law_canonical` (`t' = 1 / 2 ^ 12`, `a = 1`).
6. **F. Puente espectral de la matriz de transferencia y Hamiltoniano (`SurgeryGapClosure`,
   `TransferBridge`, `TransferHamiltonianBridge`)**:
   `quad_pow`, `eigenvalue_le_of_pow_bound`, `transfer_eigenvalue_le`,
   `transfer_spectral_gap_ge`, `transfer_spectral_gap_wilson`, `transferHamiltonian_gap_of_wilson`.
-/

@[expose] public noncomputable section

open Finset Matrix

namespace Z2WilsonAreaLaw

/-! ## A. Expansión exacta de alta temperatura (`Z2AreaLaw`) -/

/-- Valor `(-1)^x` de un elemento de `ℤ/2`. -/
def spin (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

lemma spin_zero : spin 0 = 1 := by simp [spin]

lemma spin_one : spin 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [spin, h10]

lemma spin_add (x y : ZMod 2) : spin (x + y) = spin x * spin y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases key x with rfl | rfl <;> rcases key y with rfl | rfl <;> simp [spin, h11, h10]

lemma spin_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    spin (∑ i ∈ s, f i) = ∏ i ∈ s, spin (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spin_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, spin_add, ih]

lemma univ_zmod_two : (univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma add_eq_zero_iff_eq (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;> decide

lemma sum_pi_prod {P : Type*} [Fintype P] [DecidableEq P] (h : P → ZMod 2 → ℝ) :
    ∑ u : P → ZMod 2, ∏ p, h p (u p) = ∏ p, ∑ x, h p x := by
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

lemma exp_spin_eq (β : ℝ) (x : ZMod 2) :
    Real.exp (β * spin x) = Real.cosh β * (1 + Real.tanh β * spin x) := by
  have hc := (Real.cosh_pos β).ne'
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases key x with rfl | rfl
  · rw [spin_zero, mul_one, mul_one, Real.tanh_eq_sinh_div_cosh, mul_add, mul_one,
      mul_div_cancel₀ _ hc, Real.cosh_add_sinh]
  · rw [spin_one, mul_neg, mul_one, mul_neg, mul_one, Real.tanh_eq_sinh_div_cosh, ← sub_eq_add_neg,
      mul_sub, mul_one, mul_div_cancel₀ _ hc, Real.cosh_sub_sinh]

lemma sum_spin_mul (c : ZMod 2) : ∑ x : ZMod 2, spin (c * x) = if c = 0 then 2 else 0 := by
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [univ_zmod_two, sum_pair (by decide)]
  rcases key c with rfl | rfl
  · simp [spin_zero]; norm_num
  · simp [h10, spin_zero, spin_one]

lemma sum_char {L : Type*} [Fintype L] [DecidableEq L] (d : L → ZMod 2) :
    ∑ σ : L → ZMod 2, spin (∑ l, d l * σ l) =
      if d = 0 then (2 : ℝ) ^ Fintype.card L else 0 := by
  have h1 : ∀ σ : L → ZMod 2, spin (∑ l, d l * σ l) = ∏ l, spin (d l * σ l) :=
    fun σ => spin_sum _ _
  rw [sum_congr rfl fun σ _ => h1 σ, sum_pi_prod (fun l x => spin (d l * x))]
  simp only [sum_spin_mul]
  rw [Finset.prod_ite_zero]
  by_cases hd : d = 0
  · simp [hd]
  · have hex : ∃ l, ¬ d l = 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    simp [hd, hex]

lemma tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

lemma tanh_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos β).le

section HighTemp

variable {P L : Type*} [Fintype P] [Fintype L]

/-- Variable de plaqueta `u_p = ∑_l inc p l · σ_l`. -/
def plaq (inc : P → L → ZMod 2) (σ : L → ZMod 2) (p : P) : ZMod 2 := ∑ l, inc p l * σ l

/-- Peso de Boltzmann `∏_p exp (β · s(u_p))`. -/
def weight (inc : P → L → ZMod 2) (β : ℝ) (σ : L → ZMod 2) : ℝ :=
  ∏ p, Real.exp (β * spin (plaq inc σ p))

/-- Función de partición. -/
def partition [DecidableEq L] (inc : P → L → ZMod 2) (β : ℝ) : ℝ := ∑ σ, weight inc β σ

/-- Lazo frontera `∂S`: enlaces que pertenecen a un número impar de plaquetas de `S`. -/
def boundary (inc : P → L → ZMod 2) (S : Finset P) : L → ZMod 2 := fun l => ∑ p ∈ S, inc p l

omit [Fintype P] in
/-- El lazo de Wilson de `∂S` coincide con el producto de los espines de las plaquetas de `S`. -/
lemma wilson_eq_prod (inc : P → L → ZMod 2) (S : Finset P) (σ : L → ZMod 2) :
    spin (∑ l, boundary inc S l * σ l) = ∏ p ∈ S, spin (plaq inc σ p) := by
  have : (∑ l, boundary inc S l * σ l) = ∑ p ∈ S, plaq inc σ p := by
    simp only [boundary, plaq, Finset.sum_mul]
    exact Finset.sum_comm
  rw [this, spin_sum]

/-- Valor esperado del lazo de Wilson de `∂S`. -/
def wilsonExpect [DecidableEq L] (inc : P → L → ZMod 2) (β : ℝ) (S : Finset P) : ℝ :=
  (∑ σ, weight inc β σ * spin (∑ l, boundary inc S l * σ l)) / partition inc β

/-- Suma sobre subconjuntos `S` de plaquetas con frontera `c`, pesados por `t^|S|`. -/
def highTempSum [DecidableEq L] (inc : P → L → ZMod 2) (t : ℝ) (c : L → ZMod 2) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset P).powerset with boundary inc S = c, t ^ S.card

/-- Expansión del peso de Boltzmann sobre los subconjuntos de plaquetas. -/
lemma weight_expand (inc : P → L → ZMod 2) (β : ℝ) (σ : L → ZMod 2) :
    weight inc β σ = Real.cosh β ^ Fintype.card P *
      ∑ S ∈ (Finset.univ : Finset P).powerset,
        Real.tanh β ^ S.card * ∏ p ∈ S, spin (plaq inc σ p) := by
  unfold weight
  simp only [exp_spin_eq, prod_mul_distrib, prod_const, Finset.card_univ]
  rw [Finset.prod_one_add]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const]

/-- Numerador exacto en la expansión de alta temperatura. -/
theorem numer_highTemp [DecidableEq L] (inc : P → L → ZMod 2) (β : ℝ) (c : L → ZMod 2) :
    ∑ σ, weight inc β σ * spin (∑ l, c l * σ l) =
      Real.cosh β ^ Fintype.card P * 2 ^ Fintype.card L * highTempSum inc (Real.tanh β) c := by
  have hterm : ∀ (S : Finset P) (σ : L → ZMod 2),
      (∏ p ∈ S, spin (plaq inc σ p)) * spin (∑ l, c l * σ l) =
        spin (∑ l, (boundary inc S l + c l) * σ l) := by
    intro S σ
    rw [← wilson_eq_prod, ← spin_add]
    congr 1
    simp only [add_mul, sum_add_distrib]
  have hexp : ∀ σ : L → ZMod 2, weight inc β σ * spin (∑ l, c l * σ l) =
      ∑ S ∈ (Finset.univ : Finset P).powerset, Real.cosh β ^ Fintype.card P *
        (Real.tanh β ^ S.card * ((∏ p ∈ S, spin (plaq inc σ p)) * spin (∑ l, c l * σ l))) := by
    intro σ
    rw [weight_expand, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun S _ => by ring
  have hS : ∀ S : Finset P, ∑ σ : L → ZMod 2, Real.cosh β ^ Fintype.card P *
      (Real.tanh β ^ S.card * ((∏ p ∈ S, spin (plaq inc σ p)) * spin (∑ l, c l * σ l))) =
      Real.cosh β ^ Fintype.card P * 2 ^ Fintype.card L *
        (if boundary inc S = c then Real.tanh β ^ S.card else 0) := by
    intro S
    have hiff : ((fun l => boundary inc S l + c l) = 0) ↔ boundary inc S = c := by
      constructor
      · intro h
        funext l
        exact (add_eq_zero_iff_eq _ _).mp (congrFun h l)
      · intro h
        funext l
        exact (add_eq_zero_iff_eq _ _).mpr (congrFun h l)
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_congr rfl fun σ _ => hterm S σ,
      sum_char (fun l => boundary inc S l + c l)]
    by_cases h : boundary inc S = c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      ring
  rw [sum_congr rfl fun σ _ => hexp σ, Finset.sum_comm]
  rw [sum_congr rfl fun S _ => hS S]
  unfold highTempSum
  rw [Finset.sum_filter, Finset.mul_sum]

/-- Función de partición en la expansión de alta temperatura. -/
theorem partition_highTemp [DecidableEq L] (inc : P → L → ZMod 2) (β : ℝ) :
    partition inc β =
      Real.cosh β ^ Fintype.card P * 2 ^ Fintype.card L * highTempSum inc (Real.tanh β) 0 := by
  have h := numer_highTemp inc β 0
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, spin_zero, mul_one] at h
  exact h

/-- Expansión exacta de alta temperatura para cualquier incidencia y dimensión. -/
theorem highTemp_expect [DecidableEq L] (inc : P → L → ZMod 2) (β : ℝ) (c : L → ZMod 2) :
    (∑ σ, weight inc β σ * spin (∑ l, c l * σ l)) / partition inc β =
      highTempSum inc (Real.tanh β) c / highTempSum inc (Real.tanh β) 0 := by
  rw [numer_highTemp, partition_highTemp]
  have hK : Real.cosh β ^ Fintype.card P * 2 ^ Fintype.card L ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hK

/-- Para `t ≥ 0`, la suma sobre ciclos es al menos `1` (superficie vacía). -/
theorem one_le_highTempSum_zero [DecidableEq L] (inc : P → L → ZMod 2) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ highTempSum inc t 0 := by
  unfold highTempSum
  have hmem : (∅ : Finset P) ∈ (Finset.univ : Finset P).powerset.filter
      (fun S => boundary inc S = 0) :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by funext l; simp [boundary]⟩
  calc (1 : ℝ) = t ^ (∅ : Finset P).card := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun S : Finset P => t ^ S.card)
      (fun S _ => pow_nonneg ht _) hmem

/-- Esperanza del lazo de Wilson de `∂S₀` en la expansión de alta temperatura. -/
theorem wilsonExpect_highTemp [DecidableEq L] (inc : P → L → ZMod 2) (β : ℝ) (S₀ : Finset P) :
    wilsonExpect inc β S₀ =
      highTempSum inc (Real.tanh β) (boundary inc S₀) / highTempSum inc (Real.tanh β) 0 :=
  highTemp_expect inc β (boundary inc S₀)

end HighTemp

/-! ## B. Desacoplo de polímeros — cancelación de burbujas de vacío (`PolymerBound`) -/

section Polymers

variable {P L : Type*} [Fintype P] [Fintype L]

/-- Dos plaquetas distintas son adyacentes si comparten un enlace. -/
def Adj (inc : P → L → ZMod 2) (p q : P) : Prop := p ≠ q ∧ ∃ l, inc p l ≠ 0 ∧ inc q l ≠ 0

/-- Una plaqueta es semilla del lazo `C` si contiene un enlace de `C`. -/
def IsSeed (inc : P → L → ZMod 2) (C : L → ZMod 2) (p : P) : Prop :=
  ∃ l, C l ≠ 0 ∧ inc p l ≠ 0

/-- Alcanzabilidad dentro de `S` mediante plaquetas adyacentes. -/
def ReachIn (inc : P → L → ZMod 2) (S : Finset P) : P → P → Prop :=
  Relation.ReflTransGen fun p q => p ∈ S ∧ q ∈ S ∧ Adj inc p q

/-- Una plaqueta de `S` está unida al lazo `C` si es alcanzable dentro de `S` desde una semilla. -/
def Attached (inc : P → L → ZMod 2) (S : Finset P) (C : L → ZMod 2) (p : P) : Prop :=
  p ∈ S ∧ ∃ q ∈ S, IsSeed inc C q ∧ ReachIn inc S q p

open Classical in
/-- Clúster de `S` unido al lazo `C`. -/
def cluster (inc : P → L → ZMod 2) (S : Finset P) (C : L → ZMod 2) : Finset P :=
  S.filter (Attached inc S C)

open Classical in
/-- Resto de `S` tras remover el clúster unido a `C`. -/
def restOf (inc : P → L → ZMod 2) (S : Finset P) (C : L → ZMod 2) : Finset P :=
  S.filter fun p => ¬ Attached inc S C p

open Classical in
/-- Superficies con frontera `C` cuyas plaquetas son todas alcanzables desde una semilla. -/
def attachedSets (inc : P → L → ZMod 2) (C : L → ZMod 2) : Finset (Finset P) :=
  (Finset.univ : Finset P).powerset.filter fun γ =>
    boundary inc γ = C ∧ ∀ p ∈ γ, ∃ q ∈ γ, IsSeed inc C q ∧ ReachIn inc γ q p

omit [Fintype P] [Fintype L] in
lemma mem_cluster {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2} {p : P} :
    p ∈ cluster inc S C ↔ Attached inc S C p := by
  classical
  unfold cluster
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

omit [Fintype P] [Fintype L] in
lemma mem_restOf {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2} {p : P} :
    p ∈ restOf inc S C ↔ p ∈ S ∧ p ∉ cluster inc S C := by
  classical
  unfold restOf
  simp only [Finset.mem_filter, mem_cluster]

omit [Fintype P] [Fintype L] in
lemma seed_mem_cluster {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2} {p : P}
    (hp : p ∈ S) (hs : IsSeed inc C p) : p ∈ cluster inc S C :=
  mem_cluster.mpr ⟨hp, p, hp, hs, Relation.ReflTransGen.refl⟩

omit [Fintype P] [Fintype L] in
lemma cluster_closed {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2} {p p' : P}
    (hp : p ∈ cluster inc S C) (hp' : p' ∈ S) (hadj : Adj inc p p') : p' ∈ cluster inc S C := by
  obtain ⟨hpS, q, hqS, hq, hr⟩ := mem_cluster.mp hp
  exact mem_cluster.mpr ⟨hp', q, hqS, hq, hr.tail ⟨hpS, hp', hadj⟩⟩

omit [Fintype P] [Fintype L] in
lemma no_shared_link {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2} {p p' : P}
    (hp : p ∈ cluster inc S C) (hp' : p' ∈ S) (hn : p' ∉ cluster inc S C) (l : L) :
    inc p l = 0 ∨ inc p' l = 0 := by
  by_contra h
  push Not at h
  have hne : p ≠ p' := fun e => hn (e ▸ hp)
  exact hn (cluster_closed hp hp' ⟨hne, l, h.1, h.2⟩)

omit [Fintype P] [Fintype L] in
lemma boundary_split (inc : P → L → ZMod 2) (S : Finset P) (C : L → ZMod 2) :
    boundary inc S = boundary inc (cluster inc S C) + boundary inc (restOf inc S C) := by
  classical
  funext l
  simp only [boundary, Pi.add_apply, cluster, restOf]
  exact (Finset.sum_filter_add_sum_filter_not S (Attached inc S C) fun p => inc p l).symm

omit [Fintype P] [Fintype L] in
lemma restOf_boundary {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2}
    (hS : boundary inc S = C) : boundary inc (restOf inc S C) = 0 := by
  classical
  funext l
  show ∑ p ∈ restOf inc S C, inc p l = 0
  by_cases h : ∃ p' ∈ restOf inc S C, inc p' l ≠ 0
  · obtain ⟨p', hp'R, hp'l⟩ := h
    obtain ⟨hp'S, hp'n⟩ := mem_restOf.mp hp'R
    have hC : C l = 0 := by
      by_contra hCl
      exact hp'n (seed_mem_cluster hp'S ⟨l, hCl, hp'l⟩)
    have hG : boundary inc (cluster inc S C) l = 0 :=
      Finset.sum_eq_zero fun p hp => (no_shared_link hp hp'S hp'n l).resolve_right hp'l
    have hsplit := congrFun (boundary_split inc S C) l
    rw [hS] at hsplit
    simp only [Pi.add_apply, hC, hG, zero_add] at hsplit
    exact hsplit.symm
  · push Not at h
    exact Finset.sum_eq_zero fun p hp => h p hp

omit [Fintype P] [Fintype L] in
lemma cluster_boundary {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2}
    (hS : boundary inc S = C) : boundary inc (cluster inc S C) = C := by
  have h := boundary_split inc S C
  rw [hS, restOf_boundary hS] at h
  simpa using h.symm

omit [Fintype P] [Fintype L] in
lemma cluster_attached {inc : P → L → ZMod 2} {S : Finset P} {C : L → ZMod 2} {p : P}
    (hp : p ∈ cluster inc S C) :
    ∃ q ∈ cluster inc S C, IsSeed inc C q ∧ ReachIn inc (cluster inc S C) q p := by
  obtain ⟨_, q, hqS, hq, hr⟩ := mem_cluster.mp hp
  have key : ∀ b, ReachIn inc S q b →
      b ∈ cluster inc S C ∧ ReachIn inc (cluster inc S C) q b := by
    intro b hb
    induction hb with
    | refl => exact ⟨seed_mem_cluster hqS hq, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨hbG, hrb⟩ := ih
      have hcG := cluster_closed hbG hbc.2.1 hbc.2.2
      exact ⟨hcG, hrb.tail ⟨hbG, hcG, hbc.2.2⟩⟩
  exact ⟨q, seed_mem_cluster hqS hq, hq, (key p hr).2⟩

/-- **Cancelación de burbujas de vacío**: para `t ≥ 0`,
`N(C) ≤ (∑_{γ attached} t^|γ|) · Z`. -/
theorem numerator_le [DecidableEq P] [DecidableEq L] (inc : P → L → ZMod 2)
    {t : ℝ} (ht : 0 ≤ t) (C : L → ZMod 2) :
    highTempSum inc t C ≤ (∑ γ ∈ attachedSets inc C, t ^ γ.card) * highTempSum inc t 0 := by
  classical
  unfold highTempSum
  set A := (Finset.univ : Finset P).powerset.filter fun S => boundary inc S = C with hA
  set Z := (Finset.univ : Finset P).powerset.filter fun S => boundary inc S = (0 : L → ZMod 2)
    with hZ
  let Φ : Finset P → Finset P × Finset P := fun S => (cluster inc S C, restOf inc S C)
  have hAmem : ∀ S, S ∈ A ↔ boundary inc S = C := fun S => by simp [hA]
  have hinj : Set.InjOn Φ A := by
    intro S _ S' _ h
    have e : ∀ T : Finset P, cluster inc T C ∪ restOf inc T C = T := fun T => by
      simp only [cluster, restOf]
      exact Finset.filter_union_filter_not_eq _ _
    have h1 : cluster inc S C = cluster inc S' C := congrArg Prod.fst h
    have h2 : restOf inc S C = restOf inc S' C := congrArg Prod.snd h
    rw [← e S, ← e S', h1, h2]
  have himg : ∀ S ∈ A, Φ S ∈ attachedSets inc C ×ˢ Z := by
    intro S hS
    have hS' := (hAmem S).mp hS
    simp only [attachedSets, hZ, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, Φ]
    exact ⟨⟨cluster_boundary hS', fun p hp => cluster_attached hp⟩, restOf_boundary hS'⟩
  have hcard : ∀ S : Finset P,
      t ^ S.card = t ^ (cluster inc S C).card * t ^ (restOf inc S C).card := by
    intro S
    rw [← pow_add]
    congr 1
    simp only [cluster, restOf]
    exact (Finset.card_filter_add_card_filter_not (s := S) (Attached inc S C)).symm
  calc ∑ S ∈ A, t ^ S.card
      = ∑ S ∈ A, (fun b : Finset P × Finset P => t ^ b.1.card * t ^ b.2.card) (Φ S) :=
        sum_congr rfl fun S _ => hcard S
    _ = ∑ b ∈ A.image Φ, t ^ b.1.card * t ^ b.2.card :=
        (Finset.sum_image (f := fun b : Finset P × Finset P => t ^ b.1.card * t ^ b.2.card)
          hinj).symm
    _ ≤ ∑ b ∈ attachedSets inc C ×ˢ Z, t ^ b.1.card * t ^ b.2.card :=
        sum_le_sum_of_subset_of_nonneg
          (fun b hb => by
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hb
            exact himg S hS)
          fun _ _ _ => mul_nonneg (pow_nonneg ht _) (pow_nonneg ht _)
    _ = (∑ γ ∈ attachedSets inc C, t ^ γ.card) * ∑ R ∈ Z, t ^ R.card := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

/-- Cota del cociente por superficies unidas al lazo. -/
theorem ratio_le_attached [DecidableEq P] [DecidableEq L] (inc : P → L → ZMod 2)
    {t : ℝ} (ht : 0 ≤ t) (C : L → ZMod 2) :
    highTempSum inc t C / highTempSum inc t 0 ≤ ∑ γ ∈ attachedSets inc C, t ^ γ.card := by
  have hZ : 0 < highTempSum inc t 0 := lt_of_lt_of_le one_pos (one_le_highTempSum_zero inc ht)
  rw [div_le_iff₀ hZ]
  exact numerator_le inc ht C

end Polymers

/-! ## C. Cota arbórea / Kotecký–Preiss y ley de área uniforme (`TreeBound`, `AreaLawBound`) -/

section TreeAndAreaLaw

variable {P L : Type*} [Fintype P] [DecidableEq P] [DecidableEq L]

omit [Fintype P] [DecidableEq L] in
lemma reach_erase {inc : P → L → ZMod 2} {γ : Finset P} {r q p : P}
    (hr : ReachIn inc γ q p) (hp : p ≠ r) :
    (q ≠ r ∧ ReachIn inc (γ.erase r) q p) ∨
      ∃ n ∈ γ.erase r, Adj inc r n ∧ ReachIn inc (γ.erase r) n p := by
  have key : ∀ b, ReachIn inc γ q b → b = r ∨ (q ≠ r ∧ ReachIn inc (γ.erase r) q b) ∨
      ∃ n ∈ γ.erase r, Adj inc r n ∧ ReachIn inc (γ.erase r) n b := by
    intro b hb
    induction hb with
    | refl =>
      by_cases hqr : q = r
      · exact Or.inl hqr
      · exact Or.inr (Or.inl ⟨hqr, Relation.ReflTransGen.refl⟩)
    | @tail b' c _ hbc ih =>
      by_cases hc : c = r
      · exact Or.inl hc
      · have hcγ : c ∈ γ.erase r := Finset.mem_erase.mpr ⟨hc, hbc.2.1⟩
        by_cases hb : b' = r
        · subst hb
          exact Or.inr (Or.inr ⟨c, hcγ, hbc.2.2, Relation.ReflTransGen.refl⟩)
        · have hbγ : b' ∈ γ.erase r := Finset.mem_erase.mpr ⟨hb, hbc.1⟩
          rcases ih with h | ⟨hq, hrq⟩ | ⟨n, hn, hadj, hrn⟩
          · exact absurd h hb
          · exact Or.inr (Or.inl ⟨hq, hrq.tail ⟨hbγ, hcγ, hbc.2.2⟩⟩)
          · exact Or.inr (Or.inr ⟨n, hn, hadj, hrn.tail ⟨hbγ, hcγ, hbc.2.2⟩⟩)
  rcases key p hr with h | h | h
  · exact absurd h hp
  · exact Or.inl h
  · exact Or.inr h

/-- `γ` es `T`-enraizado si cada plaqueta de `γ` es alcanzable dentro de `γ` desde `T ∩ γ`. -/
def Rooted (inc : P → L → ZMod 2) (T γ : Finset P) : Prop :=
  ∀ p ∈ γ, ∃ q ∈ γ, q ∈ T ∧ ReachIn inc γ q p

open Classical in
/-- `∑ t^|γ|` sobre los subconjuntos `T`-enraizados `γ ⊆ Q`. -/
def rootedSum (inc : P → L → ZMod 2) (t : ℝ) (Q T : Finset P) : ℝ :=
  ∑ γ ∈ Q.powerset.filter (Rooted inc T), t ^ γ.card

omit [Fintype P] [DecidableEq L] in
lemma rootedSum_empty (inc : P → L → ZMod 2) (t : ℝ) (Q : Finset P) :
    rootedSum inc t Q ∅ = 1 := by
  classical
  unfold rootedSum
  have : Q.powerset.filter (Rooted inc ∅) = {∅} := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hne
      obtain ⟨q, _, hq, _⟩ := h p hp
      simp at hq
    · rintro rfl
      exact ⟨Finset.empty_subset _, fun p hp => by simp at hp⟩
  rw [this]
  simp

open Classical in
omit [DecidableEq L] in
/-- **Cota arbórea (Kotecký–Preiss)**: si toda plaqueta tiene a lo más `Δ` vecinas y
`t (1 + a)^Δ ≤ a`, entonces `F_Q(T) ≤ (1 + a)^|T|` independientemente del volumen `|Q|`. -/
theorem rootedSum_le {inc : P → L → ZMod 2} {Δ : ℕ}
    (hdeg : ∀ p : P, (univ.filter (Adj inc p)).card ≤ Δ)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hta : t * (1 + a) ^ Δ ≤ a) :
    ∀ (n : ℕ) (Q T : Finset P), Q.card = n → T ⊆ Q → rootedSum inc t Q T ≤ (1 + a) ^ T.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro Q T hQ hT
    have hQe : Q = ∅ := Finset.card_eq_zero.mp hQ
    have hT0 : T = ∅ := Finset.subset_empty.mp (hQe ▸ hT)
    subst hT0
    rw [rootedSum_empty]
    simp
  | succ n ih =>
    intro Q T hQ hT
    by_cases hTe : T = ∅
    · subst hTe
      rw [rootedSum_empty]
      simp
    obtain ⟨r, hrT⟩ := Finset.ne_empty_iff_nonempty.mp hTe
    have hrQ : r ∈ Q := hT hrT
    have hQ'c : (Q.erase r).card = n := by
      rw [Finset.card_erase_of_mem hrQ, hQ]
      rfl
    have hT0Q' : T.erase r ⊆ Q.erase r := Finset.erase_subset_erase r hT
    have hT1Q' : T.erase r ∪ (Q.erase r).filter (Adj inc r) ⊆ Q.erase r :=
      Finset.union_subset hT0Q' (Finset.filter_subset _ _)
    have hT0c : (T.erase r).card + 1 = T.card := Finset.card_erase_add_one hrT
    have hNc : ((Q.erase r).filter (Adj inc r)).card ≤ Δ :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg r)
    have hT1c : (T.erase r ∪ (Q.erase r).filter (Adj inc r)).card ≤ (T.erase r).card + Δ :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hNc _)
    have ih0 := ih (Q.erase r) (T.erase r) hQ'c hT0Q'
    have ih1 := ih (Q.erase r) (T.erase r ∪ (Q.erase r).filter (Adj inc r)) hQ'c hT1Q'
    have h1a : (1 : ℝ) ≤ 1 + a := by linarith
    unfold rootedSum at ih0 ih1 ⊢
    rw [← Finset.sum_filter_add_sum_filter_not
      (Q.powerset.filter (Rooted inc T)) (fun γ => r ∈ γ)]
    have hA1 : ∑ γ ∈ (Q.powerset.filter (Rooted inc T)).filter (fun γ => ¬ r ∈ γ), t ^ γ.card ≤
        ∑ γ ∈ (Q.erase r).powerset.filter (Rooted inc (T.erase r)), t ^ γ.card := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg ht _
      intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hγ ⊢
      obtain ⟨⟨hγQ, hroot⟩, hrγ⟩ := hγ
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun e => hrγ (e ▸ hx), hγQ hx⟩, fun p hp => ?_⟩
      obtain ⟨q, hqγ, hqT, hreach⟩ := hroot p hp
      exact ⟨q, hqγ, Finset.mem_erase.mpr ⟨fun e => hrγ (e ▸ hqγ), hqT⟩, hreach⟩
    have hA2 : ∑ γ ∈ (Q.powerset.filter (Rooted inc T)).filter (fun γ => r ∈ γ), t ^ γ.card ≤
        t * ∑ γ ∈ (Q.erase r).powerset.filter
          (Rooted inc (T.erase r ∪ (Q.erase r).filter (Adj inc r))), t ^ γ.card := by
      have hcard : ∀ γ ∈ (Q.powerset.filter (Rooted inc T)).filter (fun γ => r ∈ γ),
          t ^ γ.card = t * t ^ (γ.erase r).card := by
        intro γ hγ
        have hr : r ∈ γ := (Finset.mem_filter.mp hγ).2
        rw [← Finset.card_erase_add_one hr, pow_succ, mul_comm]
      rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ht
      have hinj : Set.InjOn (fun γ : Finset P => γ.erase r)
          ((Q.powerset.filter (Rooted inc T)).filter (fun γ => r ∈ γ) : Set (Finset P)) := by
        intro γ hγ γ' hγ' h
        have hr : r ∈ γ := (Finset.mem_filter.mp hγ).2
        have hr' : r ∈ γ' := (Finset.mem_filter.mp hγ').2
        rw [← Finset.insert_erase hr, ← Finset.insert_erase hr']
        exact congrArg _ h
      rw [← Finset.sum_image (f := fun b : Finset P => t ^ b.card) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg ht _
      intro b hb
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      simp only [Finset.mem_filter, Finset.mem_powerset] at hγ ⊢
      obtain ⟨⟨hγQ, hroot⟩, hrγ⟩ := hγ
      refine ⟨Finset.erase_subset_erase r hγQ, fun p hp => ?_⟩
      have hpr : p ≠ r := (Finset.mem_erase.mp hp).1
      have hpγ : p ∈ γ := (Finset.mem_erase.mp hp).2
      obtain ⟨q, hqγ, hqT, hreach⟩ := hroot p hpγ
      rcases reach_erase hreach hpr with ⟨hq, hrq⟩ | ⟨n', hn', hadj, hrn⟩
      · exact ⟨q, Finset.mem_erase.mpr ⟨hq, hqγ⟩,
          Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hq, hqT⟩), hrq⟩
      · refine ⟨n', hn', Finset.mem_union_right _ ?_, hrn⟩
        exact Finset.mem_filter.mpr ⟨Finset.erase_subset_erase r hγQ hn', hadj⟩
    calc _ ≤ t * ∑ γ ∈ (Q.erase r).powerset.filter
            (Rooted inc (T.erase r ∪ (Q.erase r).filter (Adj inc r))), t ^ γ.card +
          ∑ γ ∈ (Q.erase r).powerset.filter (Rooted inc (T.erase r)), t ^ γ.card :=
          add_le_add hA2 hA1
      _ ≤ t * (1 + a) ^ ((T.erase r).card + Δ) + (1 + a) ^ (T.erase r).card := by
          refine add_le_add (mul_le_mul_of_nonneg_left (ih1.trans ?_) ht) ih0
          exact pow_le_pow_right₀ h1a hT1c
      _ = (1 + a) ^ (T.erase r).card * (1 + t * (1 + a) ^ Δ) := by
          rw [pow_add]; ring
      _ ≤ (1 + a) ^ (T.erase r).card * (1 + a) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
      _ = (1 + a) ^ T.card := by rw [← hT0c, pow_succ]

open Classical in
omit [DecidableEq L] in
/-- Cota de las superficies unidas al lazo por `(t / t')^m (1 + a)^#seeds`. -/
theorem attached_sum_le [Fintype L] {inc : P → L → ZMod 2} {Δ : ℕ}
    (hdeg : ∀ p : P, (univ.filter (Adj inc p)).card ≤ Δ)
    {t t' a : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : 0 < t') (ha : 0 ≤ a)
    (hta : t' * (1 + a) ^ Δ ≤ a) (C : L → ZMod 2) {m : ℕ}
    (hmin : ∀ γ ∈ attachedSets inc C, m ≤ γ.card) :
    ∑ γ ∈ attachedSets inc C, t ^ γ.card ≤
      (t / t') ^ m * (1 + a) ^ (univ.filter (IsSeed inc C)).card := by
  have hq0 : 0 ≤ t / t' := div_nonneg ht ht'.le
  have hq1 : t / t' ≤ 1 := (div_le_one ht').mpr htt'
  have hstep : ∀ γ ∈ attachedSets inc C, t ^ γ.card ≤ (t / t') ^ m * t' ^ γ.card := by
    intro γ hγ
    have h1 : t ^ γ.card = (t / t') ^ γ.card * t' ^ γ.card := by
      rw [← mul_pow, div_mul_cancel₀ _ ht'.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 (hmin γ hγ))
      (pow_nonneg ht'.le _)
  have hsub : attachedSets inc C ⊆
      (Finset.univ : Finset P).powerset.filter (Rooted inc (univ.filter (IsSeed inc C))) := by
    intro γ hγ
    simp only [attachedSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Rooted, Finset.mem_univ] at hγ ⊢
    intro p hp
    obtain ⟨q, hq, hseed, hr⟩ := hγ.2 p hp
    exact ⟨q, hq, hseed, hr⟩
  calc ∑ γ ∈ attachedSets inc C, t ^ γ.card
      ≤ ∑ γ ∈ attachedSets inc C, (t / t') ^ m * t' ^ γ.card := sum_le_sum hstep
    _ = (t / t') ^ m * ∑ γ ∈ attachedSets inc C, t' ^ γ.card := by rw [Finset.mul_sum]
    _ ≤ (t / t') ^ m * rootedSum inc t' Finset.univ (univ.filter (IsSeed inc C)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg ht'.le _
    _ ≤ (t / t') ^ m * (1 + a) ^ (univ.filter (IsSeed inc C)).card :=
        mul_le_mul_of_nonneg_left
          (rootedSum_le hdeg ht'.le ha hta _ Finset.univ _ rfl (Finset.subset_univ _))
          (pow_nonneg hq0 _)

open Classical in
/-- **Ley de área uniforme en el volumen para teoría gauge `ℤ₂` en acoplamiento fuerte.** -/
theorem area_law_uniform [Fintype L] {inc : P → L → ZMod 2} {Δ : ℕ}
    (hdeg : ∀ p : P, (univ.filter (Adj inc p)).card ≤ Δ)
    {β t' a : ℝ} (hβ : 0 ≤ β) (htt' : Real.tanh β ≤ t') (ht' : 0 < t') (ha : 0 ≤ a)
    (hta : t' * (1 + a) ^ Δ ≤ a) (S₀ : Finset P) {m : ℕ}
    (hmin : ∀ γ : Finset P, boundary inc γ = boundary inc S₀ → m ≤ γ.card) :
    wilsonExpect inc β S₀ ≤
      (Real.tanh β / t') ^ m *
        (1 + a) ^ (univ.filter (IsSeed inc (boundary inc S₀))).card := by
  have ht : 0 ≤ Real.tanh β := tanh_nonneg_of_nonneg hβ
  rw [wilsonExpect_highTemp]
  refine (ratio_le_attached inc ht _).trans ?_
  refine attached_sum_le hdeg ht htt' ht' ha hta _ (fun γ hγ => hmin γ ?_)
  simp only [attachedSets, Finset.mem_filter] at hγ
  exact hγ.2.1

end TreeAndAreaLaw

/-! ## D. Caja cúbica `A × B × C`, área mínima `R * T` y grado local `Δ ≤ 12` -/

section AreaBoundProjection

variable {P L Q M : Type*} [Fintype L] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- Paridad del número de plaquetas de `S` proyectadas sobre la plaqueta plana `q`. -/
def chain (κ : P → Option Q) (S : Finset P) (q : Q) : ZMod 2 :=
  ((S.filter fun p => κ p = some q).card : ZMod 2)

omit [DecidableEq P] in
theorem project_boundary (inc : P → L → ZMod 2) (inc2 : Q → M → ZMod 2) (κ : P → Option Q)
    (ρ : L → M → ZMod 2)
    (hproj : ∀ p m, ∑ l, ρ l m * inc p l = (κ p).elim 0 (fun q => inc2 q m))
    (S : Finset P) (m : M) :
    ∑ l, ρ l m * boundary inc S l = ∑ q, chain κ S q * inc2 q m := by
  have h1 : ∑ l, ρ l m * boundary inc S l = ∑ p ∈ S, (κ p).elim 0 (fun q => inc2 q m) := by
    simp only [boundary, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ => hproj p m
  have h3 : ∀ q, chain κ S q * inc2 q m = ∑ p ∈ S, if κ p = some q then inc2 q m else 0 := by
    intro q
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1, sum_congr rfl fun q _ => h3 q, Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  cases κ p <;> simp

omit [DecidableEq P] in
theorem chain_eq_of_boundary_eq (inc : P → L → ZMod 2) (inc2 : Q → M → ZMod 2)
    (κ : P → Option Q) (ρ : L → M → ZMod 2)
    (hproj : ∀ p m, ∑ l, ρ l m * inc p l = (κ p).elim 0 (fun q => inc2 q m))
    (hinj2 : ∀ u : Q → ZMod 2, (∀ m, ∑ q, u q * inc2 q m = 0) → u = 0)
    {S S₀ : Finset P} (h : boundary inc S = boundary inc S₀) : chain κ S = chain κ S₀ := by
  have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
  have h0 : ∀ m, ∑ q, (chain κ S q + chain κ S₀ q) * inc2 q m = 0 := by
    intro m
    simp only [add_mul, Finset.sum_add_distrib, ← project_boundary inc inc2 κ ρ hproj, h]
    exact hadd _
  have hu := hinj2 _ h0
  funext q
  exact (add_eq_zero_iff_eq _ _).mp (congrFun hu q)

omit [DecidableEq P] in
theorem card_ge_of_boundary_eq (inc : P → L → ZMod 2) (inc2 : Q → M → ZMod 2)
    (κ : P → Option Q) (ρ : L → M → ZMod 2)
    (hproj : ∀ p m, ∑ l, ρ l m * inc p l = (κ p).elim 0 (fun q => inc2 q m))
    (hinj2 : ∀ u : Q → ZMod 2, (∀ m, ∑ q, u q * inc2 q m = 0) → u = 0)
    {S S₀ : Finset P} (h : boundary inc S = boundary inc S₀) :
    (univ.filter fun q => chain κ S₀ q = 1).card ≤ S.card := by
  have hc := chain_eq_of_boundary_eq inc inc2 κ ρ hproj hinj2 h
  rw [← hc]
  have hsub : (univ.filter fun q => chain κ S q = 1).image some ⊆ S.image κ := by
    intro o ho
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ho
    have hq1 : chain κ S q = 1 := (mem_filter.mp hq).2
    have hne : (S.filter fun p => κ p = some q).card ≠ 0 := by
      intro h0
      have : chain κ S q = 0 := by simp [chain, h0]
      rw [this] at hq1
      exact absurd hq1 (by decide)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact mem_image.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  calc (univ.filter fun q => chain κ S q = 1).card
      = ((univ.filter fun q => chain κ S q = 1).image some).card :=
        (card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (S.image κ).card := card_le_card hsub
    _ ≤ S.card := card_image_le

end AreaBoundProjection

section Cube

variable (A B C : ℕ)

/-- Enlaces de la caja cúbica `A × B × C`: enlaces `x`, `y` y `z`. -/
abbrev CLink := (Fin A × Fin (B + 1) × Fin (C + 1)) ⊕
  ((Fin (A + 1) × Fin B × Fin (C + 1)) ⊕ (Fin (A + 1) × Fin (B + 1) × Fin C))

/-- Plaquetas de la caja cúbica `A × B × C`: plaquetas `xy`, `xz` y `yz`. -/
abbrev CPlaq := (Fin A × Fin B × Fin (C + 1)) ⊕
  ((Fin A × Fin (B + 1) × Fin C) ⊕ (Fin (A + 1) × Fin B × Fin C))

/-- Matriz de incidencia de plaquetas en enlaces de la caja `A × B × C`. -/
def cinc : CPlaq A B C → CLink A B C → ZMod 2
  | .inl (i, j, k), .inl (i', j', k') =>
      if i'.val = i.val ∧ k'.val = k.val ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0
  | .inl (i, j, k), .inr (.inl (i', j', k')) =>
      if j'.val = j.val ∧ k'.val = k.val ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0
  | .inl _, .inr (.inr _) => 0
  | .inr (.inl (i, j, k)), .inl (i', j', k') =>
      if i'.val = i.val ∧ j'.val = j.val ∧ (k'.val = k.val ∨ k'.val = k.val + 1) then 1 else 0
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl (i, j, k)), .inr (.inr (i', j', k')) =>
      if j'.val = j.val ∧ k'.val = k.val ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr (i, j, k)), .inr (.inl (i', j', k')) =>
      if i'.val = i.val ∧ j'.val = j.val ∧ (k'.val = k.val ∨ k'.val = k.val + 1) then 1 else 0
  | .inr (.inr (i, j, k)), .inr (.inr (i', j', k')) =>
      if i'.val = i.val ∧ k'.val = k.val ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0

/-- Enlaces del plano `A × B`: enlaces `x` y `y`. -/
abbrev PLink := (Fin A × Fin (B + 1)) ⊕ (Fin (A + 1) × Fin B)

/-- Incidencia de las plaquetas planas `Fin A × Fin B` sobre los enlaces del plano. -/
def pinc : Fin A × Fin B → PLink A B → ZMod 2
  | (i, j), .inl (a, b) => if a.val = i.val ∧ (b.val = j.val ∨ b.val = j.val + 1) then 1 else 0
  | (i, j), .inr (a, b) => if b.val = j.val ∧ (a.val = i.val ∨ a.val = i.val + 1) then 1 else 0

/-- Proyección de enlaces al plano (olvida la altura; enlaces `z` van a `0`). -/
def proj : CLink A B C → PLink A B → ZMod 2
  | .inl (i, j, _), .inl (a, b) => if i = a ∧ j = b then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl (i, j, _)), .inr (a, b) => if i = a ∧ j = b then 1 else 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inr _), _ => 0

/-- Proyección de plaquetas al plano (plaquetas verticales van a `none`). -/
def pplaq : CPlaq A B C → Option (Fin A × Fin B)
  | .inl (i, j, _) => some (i, j)
  | .inr _ => none

private lemma sum_collapse {n : ℕ} (c : Fin n → Prop) [DecidablePred c] (b : Fin n) :
    ∑ x : Fin n, (if c x then (if x = b then (1 : ZMod 2) else 0) else 0) =
      if c b then 1 else 0 := by
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ b) h

private lemma card_two {kC : ℕ} (k : Fin kC) :
    (((Finset.univ.filter fun x : Fin (kC + 1) => x.val = k.val ∨ x.val = k.val + 1).card : ℕ) :
      ZMod 2) = 0 := by
  have hk : k.val < kC := k.isLt
  have hfil : (Finset.univ.filter fun x : Fin (kC + 1) => x.val = k.val ∨ x.val = k.val + 1) =
      {⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
  rw [hfil, Finset.card_pair (by simp [Fin.ext_iff])]
  decide

theorem cube_proj (p : CPlaq A B C) (m : PLink A B) :
    ∑ l, proj A B C l m * cinc A B C p l = (pplaq A B C p).elim 0 (fun q => pinc A B q m) := by
  rcases p with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩ <;> rcases m with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, proj, cinc, pplaq, pinc] <;>
    simp only [mul_zero, Finset.sum_const_zero, add_zero, Option.elim_some, Option.elim_none] <;>
    simp [ite_and, Fin.val_inj, Finset.sum_ite_eq']
  · by_cases hia : i = a
    · subst hia
      simpa using sum_collapse (fun x : Fin (B + 1) => x.val = j.val ∨ x.val = j.val + 1) b
    · simp [hia, Ne.symm hia]
  · by_cases hjb : j = b
    · subst hjb
      simpa using sum_collapse (fun x : Fin (A + 1) => x.val = i.val ∨ x.val = i.val + 1) a
    · simp [hjb, Ne.symm hjb]
  · by_cases hia : i = a <;> by_cases hjb : j = b <;> simp [hia, hjb]
    exact card_two k
  · by_cases hia : i = a <;> by_cases hjb : j = b <;> simp [hia, hjb]
    exact card_two k

theorem plane_no_cycles (u : Fin A × Fin B → ZMod 2)
    (h : ∀ m : PLink A B, ∑ q, u q * pinc A B q m = 0) : u = 0 := by
  have key : ∀ n : ℕ, ∀ (a : Fin A) (j : Fin B), j.val = n → u (a, j) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a j hj
      have hm := h (.inl (a, ⟨j.val, by omega⟩))
      simp only [Fintype.sum_prod_type, pinc] at hm
      rw [Finset.sum_eq_single a (fun x _ hx => by
        have hax : ¬ (a.val = x.val) := fun h' => hx (Fin.ext h'.symm)
        simp [hax]) (fun h' => absurd (Finset.mem_univ a) h')] at hm
      simp only [true_and] at hm
      have hz : ∀ x1 ∈ (Finset.univ : Finset (Fin B)), x1 ≠ j →
          u (a, x1) * (if j.val = x1.val ∨ j.val = x1.val + 1 then 1 else 0) = 0 := by
        intro x1 _ hx1
        by_cases hlt : x1.val < j.val
        · have := ih x1.val (by omega) a x1 rfl
          simp [this]
        · have hne : x1.val ≠ j.val := fun h' => hx1 (Fin.ext h')
          have : ¬ (j.val = x1.val ∨ j.val = x1.val + 1) := by omega
          simp [this]
      rw [Finset.sum_eq_single j hz (fun h' => absurd (Finset.mem_univ j) h')] at hm
      simpa using hm
  funext ⟨a, j⟩
  exact key _ a j rfl

theorem cube_area_bound {S S₀ : Finset (CPlaq A B C)}
    (h : boundary (cinc A B C) S = boundary (cinc A B C) S₀) :
    (Finset.univ.filter fun q => chain (pplaq A B C) S₀ q = 1).card ≤ S.card :=
  card_ge_of_boundary_eq (cinc A B C) (pinc A B) (pplaq A B C) (proj A B C) (cube_proj A B C)
    (plane_no_cycles A B) h

/-- Rectángulo plano `R × T` de plaquetas `xy` a altura `k₀`. -/
def rect (R T : ℕ) (k₀ : Fin (C + 1)) : Finset (CPlaq A B C) :=
  (Finset.univ.filter fun x : Fin A × Fin B × Fin (C + 1) =>
    x.1.val < R ∧ x.2.1.val < T ∧ x.2.2 = k₀).image Sum.inl

lemma chain_rect (R T : ℕ) (k₀ : Fin (C + 1)) (q : Fin A × Fin B) :
    chain (pplaq A B C) (rect A B C R T k₀) q =
      if q.1.val < R ∧ q.2.val < T then 1 else 0 := by
  unfold chain
  by_cases hq : q.1.val < R ∧ q.2.val < T
  · have : (rect A B C R T k₀).filter (fun p => pplaq A B C p = some q) =
        {Sum.inl (q.1, q.2, k₀)} := by
      ext p
      simp only [rect, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨i, j, k⟩, ⟨_, _, hk⟩, rfl⟩, hp⟩
        simp only [pplaq, Option.some.injEq] at hp
        subst hp
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
        exact hk
      · rintro rfl
        exact ⟨⟨(q.1, q.2, k₀), ⟨hq.1, hq.2, rfl⟩, rfl⟩, by simp [pplaq]⟩
    rw [this, ite_eq_left hq]
    simp
  · have : (rect A B C R T k₀).filter (fun p => pplaq A B C p = some q) = ∅ := by
      ext p
      simp only [rect, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨⟨i, j, k⟩, ⟨hi, hj, _⟩, rfl⟩ hp
      simp only [pplaq, Option.some.injEq] at hp
      subst hp
      exact hq ⟨hi, hj⟩
    rw [this, ite_eq_right hq]
    simp

/-- **Cota de área mínima**: toda superficie con la misma frontera que el rectángulo `R × T`
tiene al menos `R * T` plaquetas. -/
theorem area_bound_rect (R T : ℕ) (hR : R ≤ A) (hT : T ≤ B) (k₀ : Fin (C + 1))
    {S : Finset (CPlaq A B C)}
    (h : boundary (cinc A B C) S = boundary (cinc A B C) (rect A B C R T k₀)) :
    R * T ≤ S.card := by
  have h1 := cube_area_bound A B C h
  have hfil : (Finset.univ.filter fun q : Fin A × Fin B =>
      chain (pplaq A B C) (rect A B C R T k₀) q = 1) =
      (Finset.univ.filter fun i : Fin A => i.val < R) ×ˢ
        (Finset.univ.filter fun j : Fin B => j.val < T) := by
    ext q
    simp only [chain_rect, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    by_cases hq : q.1.val < R ∧ q.2.val < T
    · simp [hq]
    · simp only [ite_eq_right hq]
      constructor
      · intro h0
        exact absurd h0 (by decide)
      · intro h0
        exact absurd h0 hq
  rw [hfil, Finset.card_product, Fin.card_filter_val_lt, Fin.card_filter_val_lt,
    Nat.min_eq_right hR, Nat.min_eq_right hT] at h1
  exact h1

end Cube

section AdjDegree

variable {a b c : ℕ}

private lemma card_le_two₂ (T : Finset (Fin a × Fin b × Fin c)) (x z m₁ m₂ : ℕ)
    (h : ∀ q ∈ T, q.1.val = x ∧ q.2.2.val = z ∧ (q.2.1.val = m₁ ∨ q.2.1.val = m₂)) :
    T.card ≤ 2 := by
  classical
  refine (Finset.card_le_card_of_injOn (fun q => q.2.1.val) (t := ({m₁, m₂} : Finset ℕ))
    (fun q hq => by simpa using (h q hq).2.2) ?_).trans (Finset.card_le_two)
  intro q hq q' hq' hqq
  obtain ⟨hx1, hz1, _⟩ := h q hq
  obtain ⟨hx2, hz2, _⟩ := h q' hq'
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨r1, r2, r3⟩ := q'
  dsimp only at hx1 hz1 hx2 hz2 hqq
  exact Prod.ext (Fin.ext (hx1.trans hx2.symm))
    (Prod.ext (Fin.ext hqq) (Fin.ext (hz1.trans hz2.symm)))

private lemma card_le_two₁ (T : Finset (Fin a × Fin b × Fin c)) (y z m₁ m₂ : ℕ)
    (h : ∀ q ∈ T, q.2.1.val = y ∧ q.2.2.val = z ∧ (q.1.val = m₁ ∨ q.1.val = m₂)) :
    T.card ≤ 2 := by
  classical
  refine (Finset.card_le_card_of_injOn (fun q => q.1.val) (t := ({m₁, m₂} : Finset ℕ))
    (fun q hq => by simpa using (h q hq).2.2) ?_).trans (Finset.card_le_two)
  intro q hq q' hq' hqq
  obtain ⟨hy1, hz1, _⟩ := h q hq
  obtain ⟨hy2, hz2, _⟩ := h q' hq'
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨r1, r2, r3⟩ := q'
  dsimp only at hy1 hz1 hy2 hz2 hqq
  exact Prod.ext (Fin.ext hqq)
    (Prod.ext (Fin.ext (hy1.trans hy2.symm)) (Fin.ext (hz1.trans hz2.symm)))

private lemma card_le_two₃ (T : Finset (Fin a × Fin b × Fin c)) (x y m₁ m₂ : ℕ)
    (h : ∀ q ∈ T, q.1.val = x ∧ q.2.1.val = y ∧ (q.2.2.val = m₁ ∨ q.2.2.val = m₂)) :
    T.card ≤ 2 := by
  classical
  refine (Finset.card_le_card_of_injOn (fun q => q.2.2.val) (t := ({m₁, m₂} : Finset ℕ))
    (fun q hq => by simpa using (h q hq).2.2) ?_).trans (Finset.card_le_two)
  intro q hq q' hq' hqq
  obtain ⟨hx1, hy1, _⟩ := h q hq
  obtain ⟨hx2, hy2, _⟩ := h q' hq'
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨r1, r2, r3⟩ := q'
  dsimp only at hx1 hy1 hx2 hy2 hqq
  exact Prod.ext (Fin.ext (hx1.trans hx2.symm))
    (Prod.ext (Fin.ext (hy1.trans hy2.symm)) (Fin.ext hqq))

private lemma card_filter_sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α ⊕ (β ⊕ γ) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun x => P (.inl x)).card +
        (Finset.univ.filter fun x => P (.inr (.inl x))).card +
          (Finset.univ.filter fun x => P (.inr (.inr x))).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]
  ring

private lemma card_filter_eq_zero {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : ∀ x, ¬ P x) : (Finset.univ.filter P).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => h x)

open Classical in
/-- Toda plaqueta de la caja `A × B × C` incide en a lo más `4` enlaces. -/
theorem card_links_le (A B C : ℕ) (p : CPlaq A B C) :
    (Finset.univ.filter fun l : CLink A B C => cinc A B C p l ≠ 0).card ≤ 4 := by
  rw [card_filter_sum3]
  rcases p with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · have hx := card_le_two₂ (Finset.univ.filter fun l : Fin A × Fin (B + 1) × Fin (C + 1) =>
      cinc A B C (.inl (i, j, k)) (.inl l) ≠ 0) i.val k.val j.val (j.val + 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hy := card_le_two₁ (Finset.univ.filter fun l : Fin (A + 1) × Fin B × Fin (C + 1) =>
      cinc A B C (.inl (i, j, k)) (.inr (.inl l)) ≠ 0) j.val k.val i.val (i.val + 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hz := card_filter_eq_zero (fun l : Fin (A + 1) × Fin (B + 1) × Fin C =>
      cinc A B C (.inl (i, j, k)) (.inr (.inr l)) ≠ 0) (by simp [cinc])
    omega
  · have hx := card_le_two₃ (Finset.univ.filter fun l : Fin A × Fin (B + 1) × Fin (C + 1) =>
      cinc A B C (.inr (.inl (i, j, k))) (.inl l) ≠ 0) i.val j.val k.val (k.val + 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hy := card_filter_eq_zero (fun l : Fin (A + 1) × Fin B × Fin (C + 1) =>
      cinc A B C (.inr (.inl (i, j, k))) (.inr (.inl l)) ≠ 0) (by simp [cinc])
    have hz := card_le_two₁ (Finset.univ.filter fun l : Fin (A + 1) × Fin (B + 1) × Fin C =>
      cinc A B C (.inr (.inl (i, j, k))) (.inr (.inr l)) ≠ 0) j.val k.val i.val (i.val + 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    omega
  · have hx := card_filter_eq_zero (fun l : Fin A × Fin (B + 1) × Fin (C + 1) =>
      cinc A B C (.inr (.inr (i, j, k))) (.inl l) ≠ 0) (by simp [cinc])
    have hy := card_le_two₃ (Finset.univ.filter fun l : Fin (A + 1) × Fin B × Fin (C + 1) =>
      cinc A B C (.inr (.inr (i, j, k))) (.inr (.inl l)) ≠ 0) i.val j.val k.val (k.val + 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hz := card_le_two₂ (Finset.univ.filter fun l : Fin (A + 1) × Fin (B + 1) × Fin C =>
      cinc A B C (.inr (.inr (i, j, k))) (.inr (.inr l)) ≠ 0) i.val k.val j.val (j.val + 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    omega

open Classical in
/-- Todo enlace de la caja `A × B × C` pertenece a a lo más `4` plaquetas. -/
theorem card_plaqs_le (A B C : ℕ) (l : CLink A B C) :
    (Finset.univ.filter fun p : CPlaq A B C => cinc A B C p l ≠ 0).card ≤ 4 := by
  rw [card_filter_sum3]
  rcases l with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · have hx := card_le_two₂ (Finset.univ.filter fun p : Fin A × Fin B × Fin (C + 1) =>
      cinc A B C (.inl p) (.inl (i, j, k)) ≠ 0) i.val k.val j.val (j.val - 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hy := card_le_two₃ (Finset.univ.filter fun p : Fin A × Fin (B + 1) × Fin C =>
      cinc A B C (.inr (.inl p)) (.inl (i, j, k)) ≠ 0) i.val j.val k.val (k.val - 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hz := card_filter_eq_zero (fun p : Fin (A + 1) × Fin B × Fin C =>
      cinc A B C (.inr (.inr p)) (.inl (i, j, k)) ≠ 0) (by simp [cinc])
    omega
  · have hx := card_le_two₁ (Finset.univ.filter fun p : Fin A × Fin B × Fin (C + 1) =>
      cinc A B C (.inl p) (.inr (.inl (i, j, k))) ≠ 0) j.val k.val i.val (i.val - 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hy := card_filter_eq_zero (fun p : Fin A × Fin (B + 1) × Fin C =>
      cinc A B C (.inr (.inl p)) (.inr (.inl (i, j, k))) ≠ 0) (by simp [cinc])
    have hz := card_le_two₃ (Finset.univ.filter fun p : Fin (A + 1) × Fin B × Fin C =>
      cinc A B C (.inr (.inr p)) (.inr (.inl (i, j, k))) ≠ 0) i.val j.val k.val (k.val - 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    omega
  · have hx := card_filter_eq_zero (fun p : Fin A × Fin B × Fin (C + 1) =>
      cinc A B C (.inl p) (.inr (.inr (i, j, k))) ≠ 0) (by simp [cinc])
    have hy := card_le_two₁ (Finset.univ.filter fun p : Fin A × Fin (B + 1) × Fin C =>
      cinc A B C (.inr (.inl p)) (.inr (.inr (i, j, k))) ≠ 0) j.val k.val i.val (i.val - 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    have hz := card_le_two₂ (Finset.univ.filter fun p : Fin (A + 1) × Fin B × Fin C =>
      cinc A B C (.inr (.inr p)) (.inr (.inr (i, j, k))) ≠ 0) i.val k.val j.val (j.val - 1) (by
        rintro ⟨q1, q2, q3⟩ hq
        replace hq := (Finset.mem_filter.mp hq).2
        simp only [cinc] at hq
        split_ifs at hq <;> simp only <;> first | omega | exact absurd rfl hq)
    omega

open Classical in
/-- **Grado local universal `Δ ≤ 12`**: en toda caja cúbica `A × B × C` (sin importar su tamaño),
cada plaqueta es adyacente a a lo más `12` otras. -/
theorem adj_degree_le_twelve (A B C : ℕ) (p : CPlaq A B C) :
    (Finset.univ.filter (Adj (cinc A B C) p)).card ≤ 12 := by
  set Lp : Finset (CLink A B C) := Finset.univ.filter fun l => cinc A B C p l ≠ 0 with hLp
  have hsub : (Finset.univ.filter (Adj (cinc A B C) p)) ⊆
      Lp.biUnion fun l =>
        (Finset.univ.filter fun q : CPlaq A B C => cinc A B C q l ≠ 0).erase p := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hne, l, h1, h2⟩ := hq
    refine Finset.mem_biUnion.mpr ⟨l, ?_, ?_⟩
    · simp [hLp, h1]
    · exact Finset.mem_erase.mpr ⟨Ne.symm hne, by simp [h2]⟩
  calc _ ≤ (Lp.biUnion fun l =>
        (Finset.univ.filter fun q : CPlaq A B C => cinc A B C q l ≠ 0).erase p).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ l ∈ Lp,
        ((Finset.univ.filter fun q : CPlaq A B C => cinc A B C q l ≠ 0).erase p).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ Lp, 3 := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hp : p ∈ (Finset.univ.filter fun q : CPlaq A B C => cinc A B C q l ≠ 0) := by
          simpa [hLp] using hl
        rw [Finset.card_erase_of_mem hp]
        have := card_plaqs_le A B C l
        omega
    _ = Lp.card * 3 := by simp
    _ ≤ 12 := by
        have : Lp.card ≤ 4 := card_links_le A B C p
        omega

end AdjDegree

/-! ## E. Ley de área de Wilson en cualquier caja cúbica `A × B × C` (`CubeAreaLaw`) -/

open Classical in
/-- **Ley de área de Wilson uniforme en el volumen** en cualquier caja `A × B × C`, con el grado
local `12` descargado por el teorema `adj_degree_le_twelve`. -/
theorem cube_wilson_area_law (A B C R T : ℕ) (hR : R ≤ A) (hT : T ≤ B) (k₀ : Fin (C + 1))
    {β t' a : ℝ} (hβ : 0 ≤ β) (htt' : Real.tanh β ≤ t') (ht' : 0 < t') (ha : 0 ≤ a)
    (hta : t' * (1 + a) ^ 12 ≤ a) :
    wilsonExpect (cinc A B C) β (rect A B C R T k₀) ≤
      (Real.tanh β / t') ^ (R * T) *
        (1 + a) ^ (Finset.univ.filter
          (IsSeed (cinc A B C) (boundary (cinc A B C) (rect A B C R T k₀)))).card := by
  refine area_law_uniform (fun p => adj_degree_le_twelve A B C p) hβ htt' ht' ha hta
    (rect A B C R T k₀) (m := R * T) ?_
  intro γ hγ
  exact area_bound_rect A B C R T hR hT k₀ hγ

open Classical in
/-- Forma exponencial de la ley de área de Wilson con tensión de cuerda `σ = log (t' / tanh β)`. -/
theorem cube_wilson_area_law_exp (A B C R T : ℕ) (hR : R ≤ A) (hT : T ≤ B) (k₀ : Fin (C + 1))
    {β t' a : ℝ} (hβ : 0 < β) (htt' : Real.tanh β < t') (ha : 0 ≤ a)
    (hta : t' * (1 + a) ^ 12 ≤ a) :
    wilsonExpect (cinc A B C) β (rect A B C R T k₀) ≤
      Real.exp (-(Real.log (t' / Real.tanh β) * ((R * T : ℕ) : ℝ))) *
        (1 + a) ^ (Finset.univ.filter
          (IsSeed (cinc A B C) (boundary (cinc A B C) (rect A B C R T k₀)))).card := by
  have ht : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have ht' : 0 < t' := ht.trans htt'
  have hexp : Real.exp (-(Real.log (t' / Real.tanh β) * ((R * T : ℕ) : ℝ))) =
      (Real.tanh β / t') ^ (R * T) := by
    have hlog : -(Real.log (t' / Real.tanh β) * ((R * T : ℕ) : ℝ)) =
        ((R * T : ℕ) : ℝ) * Real.log (Real.tanh β / t') := by
      rw [Real.log_div ht'.ne' ht.ne', Real.log_div ht.ne' ht'.ne']
      ring
    rw [hlog, Real.exp_natCast_mul, Real.exp_log (div_pos ht ht')]
  rw [hexp]
  exact cube_wilson_area_law A B C R T hR hT k₀ hβ.le htt'.le ht' ha hta

open Classical in
/-- **Instancia canónica constructiva** (`t' = 1 / 2 ^ 12`, `a = 1`): para toda caja `A × B × C`
(sin cota alguna en el número de plaquetas) y todo `β > 0` con `tanh β < 1 / 2 ^ 12`, el lazo de
Wilson decae exponencialmente en el área `R * T`. -/
theorem cube_wilson_area_law_canonical (A B C R T : ℕ) (hR : R ≤ A) (hT : T ≤ B) (k₀ : Fin (C + 1))
    {β : ℝ} (hβ : 0 < β) (hsmall : Real.tanh β < 1 / (2 : ℝ) ^ 12) :
    wilsonExpect (cinc A B C) β (rect A B C R T k₀) ≤
      Real.exp (-(Real.log ((1 / (2 : ℝ) ^ 12) / Real.tanh β) * ((R * T : ℕ) : ℝ))) *
        (2 : ℝ) ^ (Finset.univ.filter
          (IsSeed (cinc A B C) (boundary (cinc A B C) (rect A B C R T k₀)))).card := by
  have h := cube_wilson_area_law_exp A B C R T hR hT k₀ hβ hsmall (a := 1) (by norm_num)
    (by norm_num)
  rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h

/-! ## F. Puente espectral de matriz de transferencia y Hamiltoniano -/

/-- Coeficiente espectral de `x` en la base de autovectores de `T`. -/
def coeff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian) (j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j

/-- Expansión espectral de la forma cuadrática `x ⬝ᵥ Tᵏ x`. -/
theorem quad_pow {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian) (m : ℕ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ ((T ^ m) *ᵥ x) = ∑ j, hT.eigenvalues j ^ m * coeff hT j x ^ 2 := by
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
  have hy : Uᵀ *ᵥ x = fun j => coeff hT j x := by
    ext j
    rw [coeff, OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [U, Matrix.IsHermitian.eigenvectorUnitary, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, star_trivial, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Module.Basis.toMatrix_apply]
  rw [hy]
  simp [d, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem sum_coeff_sq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (x : Fin n → ℝ) :
    ∑ j, coeff hT j x ^ 2 = x ⬝ᵥ x := by
  have h := quad_pow hT 0 x
  simpa using h.symm

lemma single_le_quad_pow {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (hPSD : ∀ i : Fin n, 0 ≤ hT.eigenvalues i) (k : ℕ) (x : Fin n → ℝ) (j : Fin n) :
    hT.eigenvalues j ^ k * coeff hT j x ^ 2 ≤ x ⬝ᵥ ((T ^ k) *ᵥ x) := by
  rw [quad_pow hT k x]
  exact Finset.single_le_sum (f := fun i => hT.eigenvalues i ^ k * coeff hT i x ^ 2)
    (fun i _ => mul_nonneg (pow_nonneg (hPSD i) k) (sq_nonneg _))
    (Finset.mem_univ j)

/-- Si `μ^k ≤ C · α^k` para todo `k : ℕ` con `μ, α, C ≥ 0`, entonces `μ ≤ α`. -/
theorem eigenvalue_le_of_pow_bound {μ α C : ℝ} (_hμ : 0 ≤ μ) (hα : 0 ≤ α) (_hC : 0 ≤ C)
    (h : ∀ k : ℕ, μ ^ k ≤ C * α ^ k) : μ ≤ α := by
  by_contra h_gt
  push Not at h_gt
  have hμpos : 0 < μ := by linarith
  by_cases hα0 : α = 0
  · subst hα0
    have h1 := h 1
    simp only [pow_one, mul_zero] at h1
    linarith
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hq : 1 < μ / α := (one_lt_div hαpos).mpr h_gt
    have h_div : ∀ k : ℕ, (μ / α) ^ k ≤ C := by
      intro k
      rw [div_pow, div_le_iff₀ (pow_pos hαpos k)]
      exact h k
    obtain ⟨k, hk⟩ := exists_nat_gt (C / (μ / α - 1))
    have hpos_diff : 0 < μ / α - 1 := by linarith
    have hk_mul : C < (k : ℝ) * (μ / α - 1) := by
      rwa [div_lt_iff₀ hpos_diff] at hk
    have h_bern : 1 + (k : ℝ) * (μ / α - 1) ≤ (μ / α) ^ k := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ μ / α - 1 by linarith) k
      have e : 1 + (μ / α - 1) = μ / α := by ring
      rw [e] at h1
      exact h1
    have h_contra : C < C := calc
      C < (k : ℝ) * (μ / α - 1) := hk_mul
      _ < 1 + (k : ℝ) * (μ / α - 1) := by linarith
      _ ≤ (μ / α) ^ k := h_bern
      _ ≤ C := h_div k
    exact (lt_self_iff_false C).mp h_contra

theorem transfer_eigenvalue_le {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (hPSD : ∀ i : Fin n, 0 ≤ hT.eigenvalues i) {μ0 α C : ℝ} (hμ0 : 0 ≤ μ0) (hα : 0 ≤ α)
    (hC : 0 ≤ C) (x : Fin n → ℝ) (j : Fin n) (hj : coeff hT j x ≠ 0)
    (h_decay : ∀ k : ℕ, x ⬝ᵥ ((T ^ k) *ᵥ x) ≤ C * α ^ k * (μ0 ^ k * (x ⬝ᵥ x))) :
    hT.eigenvalues j ≤ α * μ0 := by
  have hc2_pos : 0 < coeff hT j x ^ 2 := sq_pos_of_ne_zero hj
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    rw [← sum_coeff_sq hT x]
    exact sum_nonneg fun _ _ => sq_nonneg _
  set C' := C * (x ⬝ᵥ x) / coeff hT j x ^ 2 with hC'_def
  have hC' : 0 ≤ C' := div_nonneg (mul_nonneg hC hxx_nonneg) hc2_pos.le
  have h_pow : ∀ k : ℕ, hT.eigenvalues j ^ k ≤ C' * (α * μ0) ^ k := by
    intro k
    have h1 := (single_le_quad_pow hT hPSD k x j).trans (h_decay k)
    have heq : C * α ^ k * (μ0 ^ k * (x ⬝ᵥ x)) = (C * (x ⬝ᵥ x)) * (α * μ0) ^ k := by
      rw [mul_pow]
      ring
    rw [heq] at h1
    rw [hC'_def, div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
    exact h1
  exact eigenvalue_le_of_pow_bound (hPSD j) (mul_nonneg hα hμ0) hC' h_pow

theorem transfer_spectral_gap_ge {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (hPSD : ∀ i : Fin n, 0 ≤ hT.eigenvalues i) {μ0 α C : ℝ} (hμ0 : 0 < μ0) (hα : 0 < α)
    (hC : 0 ≤ C) (x : Fin n → ℝ) (j : Fin n) (hj : coeff hT j x ≠ 0)
    (hμj_pos : 0 < hT.eigenvalues j)
    (h_decay : ∀ k : ℕ, x ⬝ᵥ ((T ^ k) *ᵥ x) ≤ C * α ^ k * (μ0 ^ k * (x ⬝ᵥ x))) :
    - Real.log α ≤ Real.log (μ0 / hT.eigenvalues j) := by
  have h_le := transfer_eigenvalue_le hT hPSD hμ0.le hα.le hC x j hj h_decay
  have h_div : hT.eigenvalues j / μ0 ≤ α := (div_le_iff₀ hμ0).mpr h_le
  have h_log := Real.log_le_log (div_pos hμj_pos hμ0) h_div
  have h_inv : Real.log (μ0 / hT.eigenvalues j) = - Real.log (hT.eigenvalues j / μ0) := by
    rw [← Real.log_inv, inv_div]
  rw [h_inv]
  linarith

theorem transfer_spectral_gap_wilson {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (hPSD : ∀ i : Fin n, 0 ≤ hT.eigenvalues i) {μ0 t t' a C : ℝ} (hμ0 : 0 < μ0)
    (ht : 0 < t) (htt' : t < t') (ha : 0 ≤ a) (hC : 0 ≤ C) (R : ℕ)
    (x : Fin n → ℝ) (j : Fin n) (hj : coeff hT j x ≠ 0) (hμj_pos : 0 < hT.eigenvalues j)
    (h_decay : ∀ k : ℕ, x ⬝ᵥ ((T ^ k) *ᵥ x) ≤
      C * ((t / t') ^ R * (1 + a) ^ 8) ^ k * (μ0 ^ k * (x ⬝ᵥ x))) :
    (R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a) ≤ Real.log (μ0 / hT.eigenvalues j) := by
  have ht' : 0 < t' := ht.trans htt'
  have h1a : 0 < 1 + a := by linarith
  have hq : 0 < (t / t') ^ R * (1 + a) ^ 8 :=
    mul_pos (pow_pos (div_pos ht ht') R) (pow_pos h1a 8)
  have h_gap := transfer_spectral_gap_ge hT hPSD hμ0 hq hC x j hj hμj_pos h_decay
  have h_log_split : Real.log ((t / t') ^ R * (1 + a) ^ 8) =
      (R : ℝ) * Real.log (t / t') + 8 * Real.log (1 + a) := by
    rw [Real.log_mul (pow_pos (div_pos ht ht') R).ne' (pow_pos h1a 8).ne',
      Real.log_pow, Real.log_pow]
    norm_num
  have h_neg_log : - Real.log ((t / t') ^ R * (1 + a) ^ 8) =
      (R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a) := by
    have h_inv : Real.log (t / t') = - Real.log (t' / t) := by
      rw [← Real.log_inv, inv_div]
    rw [h_log_split, h_inv]
    ring
  rwa [h_neg_log] at h_gap

/-- Energía asociada al autovalor positivo `μ` de la matriz de transferencia bajo
`H = -(1 / aLat) log T`. -/
def transferEnergy (aLat μ : ℝ) : ℝ := -(1 / aLat) * Real.log μ

theorem transferEnergy_sub_eq {aLat μ₀ μj : ℝ} (hμ₀ : 0 < μ₀) (hμj : 0 < μj) :
    transferEnergy aLat μj - transferEnergy aLat μ₀ = (1 / aLat) * Real.log (μ₀ / μj) := by
  unfold transferEnergy
  rw [Real.log_div hμ₀.ne' hμj.ne']
  ring

/-- **Brecha del Hamiltoniano de transferencia** desde la ley de área de Wilson. -/
theorem transferHamiltonian_gap_of_wilson {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) (hPSD : ∀ i : Fin n, 0 ≤ hT.eigenvalues i)
    {aLat μ0 t t' a C : ℝ} (haLat : 0 < aLat) (hμ0 : 0 < μ0)
    (ht : 0 < t) (htt' : t < t') (ha : 0 ≤ a) (hC : 0 ≤ C) (R : ℕ)
    (x : Fin n → ℝ) (j : Fin n) (hj : coeff hT j x ≠ 0) (hμj_pos : 0 < hT.eigenvalues j)
    (h_decay : ∀ k : ℕ, x ⬝ᵥ ((T ^ k) *ᵥ x) ≤
      C * ((t / t') ^ R * (1 + a) ^ 8) ^ k * (μ0 ^ k * (x ⬝ᵥ x))) :
    ((R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a)) / aLat ≤
      transferEnergy aLat (hT.eigenvalues j) - transferEnergy aLat μ0 := by
  rw [transferEnergy_sub_eq hμ0 hμj_pos]
  have h_gap := transfer_spectral_gap_wilson hT hPSD hμ0 ht htt' ha hC R x j hj hμj_pos h_decay
  have h_mul := mul_le_mul_of_nonneg_right h_gap (div_nonneg zero_le_one haLat.le)
  have heq1 : ((R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a)) * (1 / aLat) =
      ((R : ℝ) * Real.log (t' / t) - 8 * Real.log (1 + a)) / aLat := by ring
  have heq2 : Real.log (μ0 / hT.eigenvalues j) * (1 / aLat) =
      (1 / aLat) * Real.log (μ0 / hT.eigenvalues j) := by ring
  rwa [heq1, heq2] at h_mul

end Z2WilsonAreaLaw
