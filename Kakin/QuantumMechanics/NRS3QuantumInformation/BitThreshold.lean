/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib
public import Kakin.QuantumMechanics.NRS3QuantumInformation.CoherenceConstant
public import Kakin.QuantumMechanics.NRS3QuantumInformation.HorizonCost

/-!
# Le seuil du bit : en dessous de `4 ℓ_P² log 2`, ou en dessous de `d = 4`, aucune information

Le défaut de positivité `C_M(d) = C_N(d)² − 1` (constante de cohérence `C_N`, voir
`CoherenceConstant`, fermée en `π/(d+1)`) est nul pour `d = 2, 3` et strictement positif pour
`d ≥ 4`. Il joue le rôle de **porte** : la porte est ouverte exactement lorsque `C_M(d) > 0`.
Avec la porte ouverte, une frontière d'aire `A` porte `⌊A / (4 ℓ_P² log 2)⌋` bits, où
`ℓ_P² = G ħ / c³` ; avec la porte fermée, elle n'en porte aucun.

## Main results

* `CM_two`, `CM_three`, `CM_pos_of_four_le` : `C_M = 0` en `d = 2, 3`, `C_M > 0` dès `d ≥ 4`.
* `gate_iff` : pour `d ≥ 2`, la porte `C_M(d) > 0` est ouverte si et seulement si `d ≥ 4`.
* `bitsAvailable_eq_zero_of_lt` : sous l'aire du bit, zéro bit (pour tout `d`).
* `bitsAvailable_eq_zero_of_gate_closed` : en `d = 2, 3`, zéro bit (pour toute aire).
* `one_le_bitsAvailable_iff` : pour `d ≥ 2`, un bit est disponible si et seulement si
  `d ≥ 4` et `4 ℓ_P² log 2 ≤ A`.
* `bitsAvailable_mul` : `n` aires de bit portent exactement `n` bits (porte ouverte).
* `bitsAvailable_mono` : le nombre de bits est monotone en l'aire.
* `bitArea_le_iff_entropy` : `4 ℓ_P² log 2 ≤ A` si et seulement si `S(A) ≥ k_B log 2`.
* `bitArea_le_sq_iff` : pour un côté `a ≥ 0`, `4 ℓ_P² log 2 ≤ a²` si et seulement si
  `2 ℓ_P √(log 2) ≤ a`.
* `information_boundary` : tout en une conjonction.
-/

@[expose] public section

namespace NRS3QuantumInformation.BitThreshold

open Gnomon NRS3QuantumInformation.HorizonCost

/-- Le défaut de positivité `C_M(d) = C_N(d)² − 1`. -/
noncomputable def CM (d : ℕ) : ℝ := CoherenceConstantSq d - 1

/-- Le nombre de bits disponibles sur une frontière d'aire `A` : `⌊A / (4 ℓ_P² log 2)⌋` si la porte
`C_M(d) > 0` est ouverte, `0` sinon. -/
noncomputable def bitsAvailable (G hbar c : ℝ) (d : ℕ) (A : ℝ) : ℕ :=
  if 0 < CM d then ⌊A / bitArea G hbar c⌋₊ else 0

theorem CM_two : CM 2 = 0 := by
  rw [CM, CoherenceConstantSq_two]; norm_num

theorem CM_three : CM 3 = 0 := by
  rw [CM, CoherenceConstantSq_three]; norm_num

theorem CM_pos_of_four_le {d : ℕ} (hd : 4 ≤ d) : 0 < CM d := by
  rw [CM]; linarith [one_lt_CoherenceConstantSq d hd]

/-- La porte `C_M(d) > 0` est ouverte exactement à partir de `d = 4` (pour `d ≥ 2`). -/
theorem gate_iff {d : ℕ} (hd : 2 ≤ d) : 0 < CM d ↔ 4 ≤ d := by
  refine ⟨fun h => ?_, CM_pos_of_four_le⟩
  by_contra hlt
  have : d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl
  · rw [CM_two] at h; exact lt_irrefl _ h
  · rw [CM_three] at h; exact lt_irrefl _ h

theorem bitArea_pos {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) :
    0 < bitArea G hbar c := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bitArea planckLen2
  positivity

/-- Sous l'aire du bit, aucun bit n'est disponible, quel que soit `d`. -/
theorem bitsAvailable_eq_zero_of_lt {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    {d : ℕ} {A : ℝ} (h : A < bitArea G hbar c) : bitsAvailable G hbar c d A = 0 := by
  unfold bitsAvailable
  split_ifs
  · exact Nat.floor_eq_zero.mpr ((div_lt_one (bitArea_pos hG hhb hc)).mpr h)
  · rfl

/-- Avec la porte fermée (`d = 2, 3`), aucun bit n'est disponible, quelle que soit l'aire. -/
theorem bitsAvailable_eq_zero_of_gate_closed {G hbar c : ℝ} {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (A : ℝ) : bitsAvailable G hbar c d A = 0 := by
  have hg : ¬ 0 < CM d := fun h => by have := (gate_iff hd2).mp h; omega
  unfold bitsAvailable
  simp only [hg, ↓reduceIte]

/-- Un bit est disponible si et seulement si la porte est ouverte (`d ≥ 4`) et l'aire atteint
`4 ℓ_P² log 2`. -/
theorem one_le_bitsAvailable_iff {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    1 ≤ bitsAvailable G hbar c d A ↔ 4 ≤ d ∧ bitArea G hbar c ≤ A := by
  have hb := bitArea_pos hG hhb hc
  unfold bitsAvailable
  by_cases hg : 0 < CM d
  · simp only [hg, ↓reduceIte, Nat.one_le_floor_iff, one_le_div hb]
    exact ⟨fun h => ⟨(gate_iff hd).mp hg, h⟩, fun h => h.2⟩
  · simp only [hg, ↓reduceIte]
    constructor
    · intro h; omega
    · intro h; exact absurd (CM_pos_of_four_le h.1) hg

/-- Zéro bit si et seulement si la porte est fermée ou l'aire est sous celle du bit. -/
theorem bitsAvailable_eq_zero_iff {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    bitsAvailable G hbar c d A = 0 ↔ d ≤ 3 ∨ A < bitArea G hbar c := by
  have h := one_le_bitsAvailable_iff hG hhb hc hd A
  constructor
  · intro h0
    by_contra hn
    push Not at hn
    have := h.mpr ⟨by omega, hn.2⟩
    omega
  · intro h0
    by_contra hn
    have h1 : 1 ≤ bitsAvailable G hbar c d A := by omega
    have := h.mp h1
    rcases h0 with h0 | h0
    · omega
    · linarith [this.2]

/-- `n` aires de bit portent exactement `n` bits (porte ouverte). -/
theorem bitsAvailable_mul {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    bitsAvailable G hbar c d ((n : ℝ) * bitArea G hbar c) = n := by
  have hb := (bitArea_pos hG hhb hc).ne'
  unfold bitsAvailable
  simp only [CM_pos_of_four_le hd, ↓reduceIte]
  rw [mul_div_assoc, div_self hb, mul_one, Nat.floor_natCast]

/-- Le nombre de bits disponibles est monotone en l'aire. -/
theorem bitsAvailable_mono {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) (d : ℕ)
    {A A' : ℝ} (h : A ≤ A') : bitsAvailable G hbar c d A ≤ bitsAvailable G hbar c d A' := by
  unfold bitsAvailable
  split_ifs
  · exact Nat.floor_le_floor (div_le_div_of_nonneg_right h (bitArea_pos hG hhb hc).le)
  · exact le_rfl

/-- Le seuil en entropie : `4 ℓ_P² log 2 ≤ A` si et seulement si `S(A) ≥ k_B log 2`. -/
theorem bitArea_le_iff_entropy {kB G hbar c : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar)
    (hc : 0 < c) (A : ℝ) :
    bitArea G hbar c ≤ A ↔ kB * Real.log 2 ≤ bhEntropy kB G hbar c A := by
  rw [← bhEntropy_bitArea hkB hG hhb hc]
  unfold bhEntropy
  have hd : 0 < 4 * G * hbar := by positivity
  have hk : 0 < kB * c ^ 3 := by positivity
  rw [div_le_div_iff_of_pos_right hd, mul_le_mul_iff_right₀ hk]

/-- Le seuil en côté : pour `a ≥ 0`, `4 ℓ_P² log 2 ≤ a²` si et seulement si
`2 ℓ_P √(log 2) ≤ a`, avec `ℓ_P² = G ħ / c³`. -/
theorem bitArea_le_sq_iff {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) {a : ℝ}
    (ha : 0 ≤ a) :
    bitArea G hbar c ≤ a ^ 2 ↔ 2 * √(planckLen2 G hbar c * Real.log 2) ≤ a := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 ≤ planckLen2 G hbar c * Real.log 2 := by
    unfold planckLen2; positivity
  have hs : bitArea G hbar c = (2 * √(planckLen2 G hbar c * Real.log 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp]; unfold bitArea; ring
  rw [hs]
  exact sq_le_sq₀ (by positivity) ha

/-- **Frontières de l'information.** Pour `d ≥ 2` et une frontière d'aire `A` :
(i) sous l'aire du bit, zéro bit ; (ii) en `d = 2, 3`, zéro bit ; (iii) un bit est disponible si et
seulement si `d ≥ 4` et `4 ℓ_P² log 2 ≤ A` ; (iv) `n` aires de bit portent `n` bits dès `d ≥ 4`. -/
theorem information_boundary {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    (A < bitArea G hbar c → bitsAvailable G hbar c d A = 0) ∧
    (d ≤ 3 → bitsAvailable G hbar c d A = 0) ∧
    (1 ≤ bitsAvailable G hbar c d A ↔ 4 ≤ d ∧ bitArea G hbar c ≤ A) ∧
    (4 ≤ d → ∀ n : ℕ, bitsAvailable G hbar c d ((n : ℝ) * bitArea G hbar c) = n) :=
  ⟨bitsAvailable_eq_zero_of_lt hG hhb hc,
    fun h3 => bitsAvailable_eq_zero_of_gate_closed hd h3 A,
    one_le_bitsAvailable_iff hG hhb hc hd A,
    fun h4 n => bitsAvailable_mul hG hhb hc h4 n⟩

end NRS3QuantumInformation.BitThreshold
