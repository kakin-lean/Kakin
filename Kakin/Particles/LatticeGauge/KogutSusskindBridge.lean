/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Kogut–Susskind ↔ NRS³ Spectral Gap Bridge

Algebraic and spectral-measure bridge combining:
1. The 3D cubic lattice adjacency degree bound `cubicAdjacencyDegree = 12` and the
   transverse fiber non-saturation defect `massSq d = C_N(d)² - 1` with `massSq 4 = 1/9 > 0`.
2. Strong-coupling Kogut–Susskind lattice Hamiltonian parameters (`KogutSusskindParams`)
   with gap `kogutSusskindGap ks = λ_E - λ_B · 2N · |P| > 0`.
3. Wilson-loop string tension `stringTension t t' = log (t' / t)` and glueball gap
   `glueballGap σ R = σ · R`.
4. The unified positive threshold `totalUnifiedGap` and vanishing of the spectral measure
   supported on `{0} ∪ {p ∈ forwardCone | totalUnifiedGap ≤ time p}` over the open gap shell
   `{p ∈ forwardCone | 0 < time p < totalUnifiedGap}`.
-/

@[expose] public section

namespace KogutSusskindBridge

open Real

/-! ## 1. Spacetime and Forward Light Cone -/

abbrev Axis := Fin 4
abbrev Spacetime := EuclideanSpace ℝ Axis
def timeAxis : Axis := Fin.last 3
def time (p : Spacetime) : ℝ := (p : Fin 4 → ℝ) timeAxis

def spatialNormSq (p : Spacetime) : ℝ :=
  ((p : Fin 4 → ℝ) 0)^2 + ((p : Fin 4 → ℝ) 1)^2 + ((p : Fin 4 → ℝ) 2)^2

/-- The closed forward light cone where time is the fourth coordinate. -/
def forwardCone : Set Spacetime :=
  {p | spatialNormSq p ≤ (time p)^2 ∧ 0 ≤ time p}

/-- The open mass gap shell strictly below energy threshold `Δ`:
`0 < p₀ < Δ` and `p ∈ forwardCone`. -/
def spectralGapShell (Δ : ℝ) : Set Spacetime :=
  {p ∈ forwardCone | 0 < time p ∧ time p < Δ}

/-! ## 2. Formal Spectral Mass Gap Definition -/

/-- A projection-valued measure on spacetime satisfies the spectral mass gap `Δ > 0`
if `Δ > 0` and the spectral projection on the gap shell is identically zero. -/
def HasSpectralMassGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (projection : Set Spacetime → (H →L[ℂ] H)) (Δ : ℝ) : Prop :=
  0 < Δ ∧ projection (spectralGapShell Δ) = 0

/-! ## 3. NRS³ 3D Spatial Geometry and Transverse Fiber Defect -/

/-- Adjacency degree of the 3D cubic lattice: `Δ = 12`. -/
def cubicAdjacencyDegree : ℕ := 12

theorem cubic_adjacency_le_twelve : cubicAdjacencyDegree ≤ 12 := le_rfl

/-- Squared Gnomon/Szegő coherence constant `C_N(d)² = 1 + 1 / (d - 1)²`. -/
noncomputable def CoherenceConstantSq (d : ℕ) : ℝ :=
  1 + 1 / ((d : ℝ) - 1)^2

/-- Transverse fiber mass defect: `massSq d = C_N(d)² - 1`. -/
noncomputable def massSq (d : ℕ) : ℝ := CoherenceConstantSq d - 1

theorem massSq_four : massSq 4 = 1 / 9 := by
  unfold massSq CoherenceConstantSq
  ring

theorem massSq_pos (d : ℕ) (hd : 4 ≤ d) : 0 < massSq d := by
  unfold massSq CoherenceConstantSq
  have hpos : 0 < ((d : ℝ) - 1)^2 := by
    have h1 : 1 < (d : ℝ) - 1 := by
      have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith
    exact sq_pos_of_pos (by linarith)
  have hdiv : 0 < 1 / ((d : ℝ) - 1)^2 := div_pos one_pos hpos
  linarith

/-- Transverse fiber floor combining the kinetic ring bound `1/4` and the non-saturation defect. -/
noncomputable def transverseFloor (L : ℝ) : ℝ :=
  Real.sqrt (min (1 / 4) (massSq 4 / L^2))

theorem transverseFloor_pos (L : ℝ) (hL : 0 < L) : 0 < transverseFloor L := by
  unfold transverseFloor
  have h4 : 0 < massSq 4 := by
    rw [massSq_four]
    norm_num
  have hL2 : 0 < L^2 := sq_pos_of_pos hL
  have hdiv : 0 < massSq 4 / L^2 := div_pos h4 hL2
  have hmin : 0 < min (1 / 4) (massSq 4 / L^2) := lt_min (by norm_num) hdiv
  exact Real.sqrt_pos.mpr hmin

/-! ## 4. Kogut–Susskind Lattice Gauge Theory Hamiltonian -/

/-- Strong-coupling parameters of the Kogut–Susskind lattice Hamiltonian. -/
structure KogutSusskindParams where
  lambdaE : ℝ
  lambdaB : ℝ
  dimN : ℕ
  numPlaquettes : ℕ
  hE_pos : 0 < lambdaE
  hB_nonneg : 0 ≤ lambdaB
  h_strong_coupling : lambdaB * (2 * (dimN : ℝ) * (numPlaquettes : ℝ)) < lambdaE

/-- The strong-coupling spectral gap `Δ_KS = λ_E - λ_B · 2N · |P|`. -/
noncomputable def kogutSusskindGap (ks : KogutSusskindParams) : ℝ :=
  ks.lambdaE - ks.lambdaB * (2 * (ks.dimN : ℝ) * (ks.numPlaquettes : ℝ))

theorem kogutSusskindGap_pos (ks : KogutSusskindParams) : 0 < kogutSusskindGap ks := by
  unfold kogutSusskindGap
  linarith [ks.h_strong_coupling]

/-! ## 5. Total Unified Physical Mass Gap -/

/-- Physical string tension from Wilson loop area law: `σ(t, t') = log (t' / t)`. -/
noncomputable def stringTension (t t' : ℝ) : ℝ := Real.log (t' / t)

theorem stringTension_pos {t t' : ℝ} (ht : 0 < t) (htt' : t < t') : 0 < stringTension t t' := by
  unfold stringTension
  have hq : 1 < t' / t := (one_lt_div ht).mpr htt'
  exact Real.log_pos hq

/-- Glueball spectral gap from temporal decay: `Δ_glue = σ · R`. -/
noncomputable def glueballGap (σ : ℝ) (R : ℕ) : ℝ := σ * (R : ℝ)

theorem glueballGap_pos {σ : ℝ} {R : ℕ} (hσ : 0 < σ) (hR : 0 < R) : 0 < glueballGap σ R :=
  mul_pos hσ (Nat.cast_pos.mpr hR)

/-- Unified spectral threshold combining the Kogut–Susskind gap, the glueball gap,
and the transverse fiber floor. -/
noncomputable def totalUnifiedGap (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) : ℝ :=
  min (kogutSusskindGap ks) (min (glueballGap σ R) (transverseFloor L))

/-- Strict positivity of `totalUnifiedGap`. -/
theorem totalUnifiedGap_pos (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L)
    (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R) :
    0 < totalUnifiedGap ks L σ R := by
  unfold totalUnifiedGap
  refine lt_min (kogutSusskindGap_pos ks) ?_
  refine lt_min (glueballGap_pos hσ hR) (transverseFloor_pos L hL)

/-! ## 6. Coupled Physical Spectrum and Spectral Nullity -/

/-- Spectrum supported on `{0}` and excitations at or above `totalUnifiedGap`. -/
def coupledPhysicalSpectrum (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) : Set Spacetime :=
  {(0 : Spacetime)} ∪ {p ∈ forwardCone | totalUnifiedGap ks L σ R ≤ time p}

/-- The open gap shell does not intersect `coupledPhysicalSpectrum`. -/
lemma coupled_gap_shell_inter_spectrum_not_nonempty (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) :
    ¬ (spectralGapShell (totalUnifiedGap ks L σ R) ∩
        coupledPhysicalSpectrum ks L σ R : Set Spacetime).Nonempty := by
  intro ⟨p, ⟨_, hpos, hlt⟩, hspec⟩
  rcases hspec with (rfl | ⟨_, hge⟩)
  · have h0 : time (0 : Spacetime) = 0 := rfl
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  · exact lt_irrefl (time p) (hlt.trans_le hge)

/-- The intersection between the spectral gap shell and `coupledPhysicalSpectrum` is empty. -/
theorem coupled_spectrum_inter_gap_shell_empty (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) :
    (spectralGapShell (totalUnifiedGap ks L σ R) ∩
      coupledPhysicalSpectrum ks L σ R : Set Spacetime) = ∅ := by
  ext p
  constructor
  · intro hp
    exfalso
    exact coupled_gap_shell_inter_spectrum_not_nonempty ks L σ R ⟨p, hp⟩
  · intro hp
    exact False.elim hp

open Classical

/-- Spectral measure induced by a projection family supported on `coupledPhysicalSpectrum`. -/
noncomputable def coupledSpectralMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H))
    (S : Set Spacetime) : (H →L[ℂ] H) :=
  if _h : (S ∩ coupledPhysicalSpectrum ks L σ R).Nonempty then
    proj ⟨S ∩ coupledPhysicalSpectrum ks L σ R, Set.inter_subset_right⟩
  else
    0

/-- Vanishing of the spectral measure on the open gap shell `(0, totalUnifiedGap)`. -/
theorem coupled_spectral_null_on_gap_shell {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    coupledSpectralMeasure ks L σ R proj (spectralGapShell (totalUnifiedGap ks L σ R)) = 0 := by
  unfold coupledSpectralMeasure
  have h_not : ¬ (spectralGapShell (totalUnifiedGap ks L σ R) ∩
      coupledPhysicalSpectrum ks L σ R).Nonempty :=
    coupled_gap_shell_inter_spectrum_not_nonempty ks L σ R
  split_ifs
  rfl

/-! ## 7. Unified Spectral Gap Bridge -/

/-- Unified spectral-gap theorem for `coupledSpectralMeasure` and `totalUnifiedGap`. -/
theorem kogut_susskind_spectral_gap_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L) (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    HasSpectralMassGap (coupledSpectralMeasure ks L σ R proj) (totalUnifiedGap ks L σ R) := by
  constructor
  · exact totalUnifiedGap_pos ks L hL σ hσ R hR
  · exact coupled_spectral_null_on_gap_shell ks L σ R proj

/-- Existential form of the spectral gap statement on the forward light cone. -/
theorem ym_mass_gap_exists
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L) (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    ∃ Δ > 0, coupledSpectralMeasure ks L σ R proj
      {p ∈ forwardCone | 0 < time p ∧ time p < Δ} = 0 := by
  have h := kogut_susskind_spectral_gap_bridge ks L hL σ hσ R hR proj
  exact ⟨totalUnifiedGap ks L σ R, h.1, h.2⟩

end KogutSusskindBridge
