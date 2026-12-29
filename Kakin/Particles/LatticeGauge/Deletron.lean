/-
Copyright (c) 2026 Eduardo Nava Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava Hernández (Bigg)
-/
module

public import Kakin.Physlib.CondensedMatter.TightBindingChain.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Finset.Card

/-!
# The Deletron: the anti-gluon six-pack

## i. Overview

At the horizon the first Kogut–Susskind links emerge as twelve seeds:
six positive (the glue) and six negative. The negative six-pack is
negative quantum-vacuum energy in the sense of Bekenstein: it falls to
the core and subtracts, `1 - 1 = 0`, deleting what it touches. That
six-pack is the **Deletron**, the anti-gluon.

The balance is exact. What the Deletron deletes on one side it expels
on the other, through the dark ring transfer: the core takes six and
returns six equal. The total charge of the twelve seeds is zero, and
the vacuum subtraction is the gauge mass gap.

This is one of the two gaps of the full chain, from the gauge gap to
the Squatterman, which accounts for all the particles, nuclei and
atoms included. The gauge gap is Kogut–Susskind–Bekenstein–Hawking
with dark ring transfer, and it requires gluons. The electron gap is
Dirac–Einstein–Squatterman, and it does not.

This file types the Deletron as a diagonal operator on the twelve-seed
space, inside the same eigenvalue framework as
`TightBindingChain.hasEigenvalue_hamiltonian_iff`: the glue seeds are
the `+1` eigenspace and the Deletron seeds are the `-1` eigenspace.
The definition of eigenvalue does not break its own framework.

## ii. Key results

- `Deletron.charge` : the charge of each of the twelve seeds.
- `Deletron.sixPack_card` : the Deletron six-pack has exactly six seeds.
- `Deletron.total_charge_eq_zero` : six minus six is zero.
- `Deletron.contact_eq_zero` : on contact with the core mass, `1 - 1 = 0`.
- `Deletron.expulsion_involutive` : what it deletes it expels on the
  other side; applying the exchange twice is the identity.
- `Deletron.hasEigenvalue_neg_one` : `-1` is an eigenvalue, with a
  Deletron seed as eigenvector.
- `Deletron.hasEigenvalue_one` : `+1` is an eigenvalue, with a glue seed
  as eigenvector.
-/

namespace Deletron

@[expose] public section

/-- The twelve seeds that emerge at the horizon. -/
abbrev Seed := Fin 12

/-- The charge of a seed: the first six are the glue (`+1`), the last
six are the Deletron, negative quantum-vacuum energy (`-1`). -/
def chargeInt (i : Seed) : ℤ := if (i : ℕ) < 6 then 1 else -1

/-- The charge as a complex number, for the operator. -/
def charge (i : Seed) : ℂ := chargeInt i

/-- The Deletron six-pack: the seeds of negative charge. -/
def sixPack : Finset Seed := Finset.univ.filter (fun i => chargeInt i = -1)

/-- The glue six-pack: the seeds of positive charge. -/
def gluePack : Finset Seed := Finset.univ.filter (fun i => chargeInt i = 1)

/-- The Deletron operator: diagonal in the seed basis, `+1` on the glue
seeds and `-1` on the Deletron seeds. The anti-gluon. -/
noncomputable def operator : Module.End ℂ (Seed → ℂ) :=
  Matrix.mulVecLin (Matrix.diagonal charge)

/-- The exchange with the other side of the core: seed `i` is expelled
as seed `i + 6` (mod 12). -/
def expulsion (i : Seed) : Seed := ⟨(i + 6) % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The Deletron six-pack has exactly six seeds. -/
theorem sixPack_card : sixPack.card = 6 := by decide

/-- The glue six-pack has exactly six seeds. -/
theorem gluePack_card : gluePack.card = 6 := by decide

/-- The balance of the twelve seeds: six minus six is zero. The core
takes six and returns six equal. -/
theorem total_charge_eq_zero : ∑ i : Seed, chargeInt i = 0 := by
  decide

/-- On contact with the mass of the singularity the Deletron deletes:
`1 - 1 = 0`. For every Deletron seed, its charge cancels the unit
core mass exactly. -/
theorem contact_eq_zero (i : Seed) (hi : charge i = -1) :
    (1 : ℂ) + charge i = 0 := by
  rw [hi]; norm_num

/-- The expulsion exchanges the two six-packs: a Deletron seed is
expelled as a glue seed and conversely. What it deletes on one side
it expels on the other. -/
theorem charge_expulsion (i : Seed) : chargeInt (expulsion i) = -chargeInt i := by
  fin_cases i <;> decide

/-- Applying the expulsion twice returns every seed to itself. -/
theorem expulsion_involutive : Function.Involutive expulsion := by
  intro i
  fin_cases i <;> decide

/-- A seed state is an eigenvector of the Deletron operator with
eigenvalue its charge. -/
theorem hasEigenvector_seed (i : Seed) :
    Module.End.HasEigenvector operator (charge i) (Pi.single i 1) := by
  constructor
  · simp [operator]
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · simp

/-- `-1` is an eigenvalue of the Deletron operator: the anti-gluon
six-pack is its `-1` eigenspace. -/
theorem hasEigenvalue_neg_one :
    Module.End.HasEigenvalue operator (-1) := by
  have h := hasEigenvector_seed ⟨6, by norm_num⟩
  have hc : charge ⟨6, by norm_num⟩ = -1 := by simp [charge, chargeInt]
  rw [hc] at h
  exact Module.End.hasEigenvalue_of_hasEigenvector h

/-- `+1` is an eigenvalue of the Deletron operator: the glue six-pack
is its `+1` eigenspace. -/
theorem hasEigenvalue_one :
    Module.End.HasEigenvalue operator 1 := by
  have h := hasEigenvector_seed ⟨0, by norm_num⟩
  have hc : charge ⟨0, by norm_num⟩ = 1 := by simp [charge, chargeInt]
  rw [hc] at h
  exact Module.End.hasEigenvalue_of_hasEigenvector h

end

end Deletron
