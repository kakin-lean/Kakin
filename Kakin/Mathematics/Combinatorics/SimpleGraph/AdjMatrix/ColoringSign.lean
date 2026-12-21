/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Diagonal sign matrix of a proper two-colouring

Ported from Tau Ceti PR #61848 (Roadmap #7279, `BipartiteSpectralInequalities`)
to pure Mathlib.

On a finite simple graph `G` with a proper two-colouring `c : G.Coloring Bool`, the diagonal sign
matrix `SimpleGraph.coloringSign R c` (`-1` on `true`, `1` on `false`) is symmetric, squares to
`1`, and anticommutes with `G.adjMatrix R` over any `NonAssocRing R`.

## Main results

* `SimpleGraph.coloringSign`: the diagonal sign matrix of a proper two-colouring.
* `SimpleGraph.coloringSign_mul_self`: `S * S = 1`.
* `SimpleGraph.coloringSign_mul_adjMatrix`: `S * A = -(A * S)`.
-/

@[expose] public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The diagonal `±1` sign matrix associated to a proper two-colouring `c : G.Coloring Bool`. -/
def coloringSign (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V} (c : G.Coloring Bool) :
    Matrix V V R :=
  diagonal fun x => if c x then -1 else 1

theorem coloringSign_def (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
    (c : G.Coloring Bool) :
    coloringSign R c = diagonal fun x => if c x then -1 else 1 := rfl

@[simp]
theorem coloringSign_apply (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
    (c : G.Coloring Bool) (i j : V) :
    coloringSign R c i j = if i = j then (if c i then -1 else 1) else 0 := by
  simp [coloringSign, diagonal_apply]

/-- The colouring sign matrix is symmetric. -/
theorem isSymm_coloringSign (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
    (c : G.Coloring Bool) :
    (coloringSign R c).IsSymm :=
  isSymm_diagonal _

variable [Fintype V]

/-- Action of `coloringSign R c` on a vector `v : V → R`. -/
@[simp]
theorem coloringSign_mulVec (R : Type*) [NonAssocRing R] {G : SimpleGraph V}
    (c : G.Coloring Bool) (v : V → R) (x : V) :
    (coloringSign R c *ᵥ v) x = (if c x then -1 else 1) * v x := by
  simp [coloringSign, mulVec_diagonal]

/-- The colouring sign matrix squares to the identity. -/
@[simp]
theorem coloringSign_mul_self (R : Type*) [NonAssocRing R] {G : SimpleGraph V}
    (c : G.Coloring Bool) :
    coloringSign R c * coloringSign R c = 1 := by
  rw [coloringSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  cases c x <;> simp

/-- For a proper two-colouring, `coloringSign R c` anticommutes with `G.adjMatrix R`. -/
theorem coloringSign_mul_adjMatrix (R : Type*) [NonAssocRing R] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.Coloring Bool) :
    coloringSign R c * G.adjMatrix R = -(G.adjMatrix R * coloringSign R c) := by
  ext i j
  simp only [coloringSign, diagonal_mul, adjMatrix_apply]
  by_cases h : G.Adj i j
  · have hc := c.valid h
    cases hi : c i <;> cases hj : c j <;> simp_all
  · simp [h]

end SimpleGraph
