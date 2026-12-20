/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Fisher information cutoff limit

Formalizes the submaximal realization induced by the inverse Fisher information
weighted by a Lorentzian colored-noise spectrum with positive cutoff:
`intensidad = informacion⁻¹ * (amplitud / (frecuencia² + cutoff²))`.
Every realization stays strictly inside `(0, umbral)` and can approximate
`umbral` arbitrarily closely from below.
-/

@[expose] public section

namespace Kakin.InformationTheory.FisherCutoff

/-- Scalar Cramér–Rao certificate: positive Fisher information lower-bounding variance. -/
structure CertificadoFisher where
  informacion : ℝ
  varianza : ℝ
  informacion_pos : 0 < informacion
  varianza_nonneg : 0 ≤ varianza
  cramer_rao : informacion⁻¹ ≤ varianza

theorem CertificadoFisher.inversa_informacion_pos (F : CertificadoFisher) :
    0 < F.informacion⁻¹ :=
  inv_pos.mpr F.informacion_pos

/-- Lorentzian colored-noise spectrum `amplitud / (frecuencia² + cutoff²)`. -/
structure RuidoColoreadoCutoff where
  amplitud : ℝ
  cutoff : ℝ
  frecuencia : ℝ
  amplitud_pos : 0 < amplitud
  cutoff_pos : 0 < cutoff

noncomputable def RuidoColoreadoCutoff.espectro (R : RuidoColoreadoCutoff) : ℝ :=
  R.amplitud / (R.frecuencia ^ 2 + R.cutoff ^ 2)

theorem RuidoColoreadoCutoff.espectro_pos (R : RuidoColoreadoCutoff) :
    0 < R.espectro := by
  have hω : 0 ≤ R.frecuencia ^ 2 := sq_nonneg R.frecuencia
  have hκ : 0 < R.cutoff ^ 2 := sq_pos_of_pos R.cutoff_pos
  exact div_pos R.amplitud_pos (by linarith)

/-- Motor combining inverse Fisher information with the colored-noise spectrum. -/
structure MotorCaosFisher where
  fisher : CertificadoFisher
  ruido : RuidoColoreadoCutoff

noncomputable def MotorCaosFisher.intensidad (M : MotorCaosFisher) : ℝ :=
  M.fisher.informacion⁻¹ * M.ruido.espectro

theorem MotorCaosFisher.intensidad_pos (M : MotorCaosFisher) :
    0 < M.intensidad :=
  mul_pos M.fisher.inversa_informacion_pos M.ruido.espectro_pos

/-- Open upper threshold (`valor > 0`). -/
structure UmbralCaosHeisenberg where
  valor : ℝ
  valor_pos : 0 < valor

/-- Submaximal normalization `valor * intensidad / (1 + intensidad)`. -/
noncomputable def UmbralCaosHeisenberg.realizar (U : UmbralCaosHeisenberg)
    (M : MotorCaosFisher) : ℝ :=
  U.valor * M.intensidad / (1 + M.intensidad)

theorem realizar_pos_y_lt_umbral (U : UmbralCaosHeisenberg) (M : MotorCaosFisher) :
    0 < U.realizar M ∧ U.realizar M < U.valor := by
  have hden : 0 < 1 + M.intensidad := by linarith [M.intensidad_pos]
  constructor
  · exact div_pos (mul_pos U.valor_pos M.intensidad_pos) hden
  · apply (div_lt_iff₀ hden).2
    nlinarith [U.valor_pos, M.intensidad_pos]

theorem aproxima_umbral (U : UmbralCaosHeisenberg)
    (ε : ℝ) (hε : 0 < ε) (hεU : ε < U.valor) :
    ∃ χ : ℝ, (0 < χ ∧ χ < U.valor) ∧ U.valor - ε < χ := by
  refine ⟨U.valor - ε / 2, ?_, ?_⟩
  · constructor <;> linarith [U.valor_pos]
  · linarith

end Kakin.InformationTheory.FisherCutoff
