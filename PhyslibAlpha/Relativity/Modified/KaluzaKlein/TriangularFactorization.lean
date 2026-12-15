/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# Upper-unitriangular vielbein factorization of the Kaluza–Klein metric

Congruence factorization `G = U diag(g4, φ²) Uᵀ` with `det U = 1`.

## i. Overview

Expressing the five-dimensional Kaluza–Klein metric `kkMetricMatrix D` as the upper-unitriangular
congruence `kkTriangular D.A * kkBlockDiag D.M D.x D.φ * (kkTriangular D.A)ᵀ` isolates the gauge
potential into a unit-determinant shearing transformation `det (kkTriangular A) = 1`. The base
block is built from the upstream `CoordinateMetric.gComp D.x`, and the fifth direction is the
compact-circle index `circleIndex` of `Fin 1 ⊕ Fin 4`.

## ii. Key results

- `kkTriangular`, `kkBlockDiag` : upper-unitriangular frame matrix and block-diagonal core.
- `det_kkTriangular` : `det (kkTriangular A) = 1`.
- `kkMetric_eq_triangular_conj` : congruence factorization `G = U B Uᵀ`.

## iii. Table of contents

- A. Triangular factorization and determinant

## iv. References

* Theodor Kaluza, *Zum Unitätsproblem der Physik*, *Sitzungsberichte der Preußischen Akademie der
  Wissenschaften zu Berlin, Mathematisch-Physikalische Klasse* (1921), pp. 966-972.
  [ref: Kaluza1921]
* Oskar Klein, *Quantentheorie und fünfdimensionale Relativitätstheorie*, *Zeitschrift für Physik*
  37, pp. 895-906 (1926), Sec. 1-2. [ref: Klein1926]
* Oskar Klein, *The Atomicity of Electricity as a Quantum Theory Law*, *Nature* 118, p. 516 (1926).
  [ref: Klein1926Nature]
* J. M. Overduin and P. S. Wesson, *Kaluza-Klein Gravity*, *Physics Reports* 283, pp. 303-380
  (1997), Sec. 2.3 (https://arxiv.org/pdf/gr-qc/9805018#page=11). [ref: OverduinWesson1997]
-/

@[expose] public section

namespace GeneralRelativity.Modified.KaluzaKlein

/-!

## A. Triangular factorization and determinant

Factoring the gauge potential `A_μ` into a unitriangular shear matrix isolates the determinant
contribution of the fifth-dimensional dilaton `φ`.

-/

/-- Upper-unitriangular Kaluza–Klein frame matrix `U` with `U_{μ4} = A_μ` and `1` on the
diagonal. -/
def kkTriangular (A : Lorentz.Vector 3) :
    Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ :=
  fun i j =>
    if i = j then 1
    else if j = circleIndex then
      match baseIndex i with
      | some a => A a
      | none => 0
    else 0

/-- Block-diagonal five-dimensional matrix `diag(g4, φ²)` built from a base
`CoordinateMetric 3` at `x : SpaceTime 3` and dilaton `φ`. -/
noncomputable def kkBlockDiag (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ) :
    Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ :=
  fun i j =>
    match baseIndex i, baseIndex j with
    | some a, some b => C.gComp x a b
    | some _, none => 0
    | none, some _ => 0
    | none, none => φ ^ 2

/-- The upper-unitriangular Kaluza–Klein frame matrix `kkTriangular A` has unit determinant. -/
lemma det_kkTriangular (A : Lorentz.Vector 3) :
    Matrix.det (kkTriangular A) = 1 := by
  rw [← Matrix.det_submatrix_equiv_self kkFiveEquiv (kkTriangular A)]
  have htri : (kkTriangular A).submatrix kkFiveEquiv kkFiveEquiv |>.IsUpperTriangular := by
    intro i j hij
    have hne : kkFiveEquiv i ≠ kkFiveEquiv j := by
      intro h
      exact (ne_of_gt hij) (kkFiveEquiv.injective h)
    have hj4 : j ≠ 4 := by
      intro h
      subst j
      exact absurd hij (not_lt.mpr (Fin.le_last i))
    have hcircle : kkFiveEquiv j ≠ circleIndex := by
      intro h
      apply hj4
      apply kkFiveEquiv.injective
      rw [h, kkFiveEquiv_four]
    simp [Matrix.submatrix_apply, kkTriangular, hne, hcircle]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Matrix.submatrix_apply, kkTriangular]

/-- Congruence factorization `kkMetricMatrix D = U * diag(g4, φ²) * Uᵀ`. -/
lemma kkMetric_eq_triangular_conj (D : KaluzaKleinData) :
    kkMetricMatrix D =
      kkTriangular D.A * kkBlockDiag D.M D.x D.φ * (kkTriangular D.A).transpose := by
  refine matrix_eq_of_reindex_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, kkMetricMatrix, kkMetricComp, kkTriangular,
      kkBlockDiag, baseIndex, circleIndex] <;>
    ring

/-- The structure form of `kkMetric_eq_triangular_conj`, acting directly on a `KaluzaKleinData`. -/
lemma KaluzaKleinData.metric_eq_triangular_conj (D : KaluzaKleinData) :
    kkMetricMatrix D =
      kkTriangular D.A * kkBlockDiag D.M D.x D.φ * (kkTriangular D.A).transpose :=
  kkMetric_eq_triangular_conj D

end GeneralRelativity.Modified.KaluzaKlein
