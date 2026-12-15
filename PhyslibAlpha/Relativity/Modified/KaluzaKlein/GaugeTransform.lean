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

# Compact-circle diffeomorphisms and `U(1)` gauge transformations

Volume-preserving 5D coordinate shifts `x'^4 = x^4 + λ(x^μ)` induce the electromagnetic gauge
transformation `A_μ ↦ A_μ + ∂_μ λ` on the Kaluza–Klein metric.

## i. Overview

A coordinate diffeomorphism shifting the compact fifth coordinate `x^4` by a scalar function
`λ(x^μ)` has Jacobian `kkGaugeJacobian (∂λ)` of unit determinant, and pulls the five-dimensional
metric `kkMetricMatrix D` back to `kkMetricMatrix (D.gaugeShift ∂λ)`. Here the base coordinates
are the upstream `SpaceTime 3` indices `Fin 1 ⊕ Fin 3`, embedded in the five-dimensional index set
`Fin 1 ⊕ Fin 4` with compact-circle index `circleIndex`.

## ii. Key results

- `kkGaugeJacobian` : Jacobian matrix of a compact-circle shift.
- `det_kkGaugeJacobian` : unit determinant (`det J = 1`).
- `kkGaugeJacobian_pullback` : pullback equivalence with `U(1)` gauge transformations.

## iii. Table of contents

- A. Compact-circle diffeomorphisms and U(1) gauge transformations

## iv. References

* Theodor Kaluza, *Zum Unitätsproblem der Physik*, *Sitzungsberichte der Preußischen Akademie der
  Wissenschaften zu Berlin, Mathematisch-Physikalische Klasse* (1921), pp. 966-972.
  [ref: Kaluza1921]
* Oskar Klein, *Quantentheorie und fünfdimensionale Relativitätstheorie*, *Zeitschrift für Physik*
  37, pp. 895-906 (1926), Sec. 1-2. [ref: Klein1926]
* Oskar Klein, *The Atomicity of Electricity as a Quantum Theory Law*, *Nature* 118, p. 516 (1926).
  [ref: Klein1926Nature]
* J. M. Overduin and P. S. Wesson, *Kaluza-Klein Gravity*, *Physics Reports* 283, pp. 303-380
  (1997), Sec. 2 (https://arxiv.org/pdf/gr-qc/9805018#page=8). [ref: OverduinWesson1997]
-/

@[expose] public section

namespace GeneralRelativity.Modified.KaluzaKlein

/-!

## A. Compact-circle diffeomorphisms and U(1) gauge transformations

Volume-preserving shifts along the compact fifth circle act on the five-dimensional metric by
shifting the four-dimensional electromagnetic potential `A_μ ↦ A_μ + ∂_μ λ`.

-/

/-- Jacobian matrix `(∂x'^A / ∂x^B)` of a five-dimensional compact-circle coordinate shift
`x'^4 = x^4 + λ(x^μ)` with four-dimensional gradient `dlam_μ = ∂_μ λ`. -/
def kkGaugeJacobian (dlam : Fin 1 ⊕ Fin 3 → ℝ) :
    Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ :=
  fun i j =>
    if i = j then 1
    else if i = circleIndex then
      match baseIndex j with
      | some a => dlam a
      | none => 0
    else 0

/-- The gauge-shifted Kaluza–Klein configuration `A_μ ↦ A_μ + dlam_μ`. -/
def KaluzaKleinData.gaugeShift (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) : KaluzaKleinData :=
  { D with A := ⟨fun a => D.A a + dlam a⟩ }

/-- Components of the gauge-shifted potential are `A_μ + dlam_μ`. -/
@[simp] lemma KaluzaKleinData.gaugeShift_A (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) (a : Fin 1 ⊕ Fin 3) :
    (D.gaugeShift dlam).A a = D.A a + dlam a := rfl

/-- A compact-circle shift is volume-preserving: `det (kkGaugeJacobian dlam) = 1`. -/
lemma det_kkGaugeJacobian (dlam : Fin 1 ⊕ Fin 3 → ℝ) :
    Matrix.det (kkGaugeJacobian dlam) = 1 := by
  rw [← Matrix.det_submatrix_equiv_self kkFiveEquiv (kkGaugeJacobian dlam)]
  rw [← Matrix.det_transpose]
  have htri :
      ((kkGaugeJacobian dlam).submatrix kkFiveEquiv kkFiveEquiv).transpose.IsUpperTriangular := by
    intro i j hij
    have hne : kkFiveEquiv j ≠ kkFiveEquiv i := by
      intro h
      exact (ne_of_lt hij) (kkFiveEquiv.injective h)
    have hj4 : j ≠ 4 := by
      intro h
      subst j
      exact absurd hij (not_lt.mpr (Fin.le_last i))
    have hcircle : kkFiveEquiv j ≠ circleIndex := by
      intro h
      apply hj4
      apply kkFiveEquiv.injective
      rw [h, kkFiveEquiv_four]
    simp [Matrix.submatrix_apply, Matrix.transpose_apply, kkGaugeJacobian, hne, hcircle]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Matrix.submatrix_apply, Matrix.transpose_apply, kkGaugeJacobian]

/-- Five-dimensional diffeomorphism-to-`U(1)`-gauge theorem: pulling back `kkMetricMatrix D` by
the compact-circle shift Jacobian `kkGaugeJacobian dlam` shifts the 4D electromagnetic potential by
`A_μ ↦ A_μ + dlam_μ` while leaving `M`, `x` and `φ` invariant. -/
lemma kkGaugeJacobian_pullback (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) :
    (kkGaugeJacobian dlam).transpose * kkMetricMatrix D * kkGaugeJacobian dlam =
      kkMetricMatrix (D.gaugeShift dlam) := by
  refine matrix_eq_of_reindex_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, kkGaugeJacobian, kkMetricMatrix, kkMetricComp,
      baseIndex, circleIndex, KaluzaKleinData.gaugeShift] <;>
    ring

/-- The structure form of `kkGaugeJacobian_pullback`, acting directly on a `KaluzaKleinData`. -/
lemma KaluzaKleinData.gaugeJacobian_pullback (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) :
    (kkGaugeJacobian dlam).transpose * kkMetricMatrix D * kkGaugeJacobian dlam =
      kkMetricMatrix (D.gaugeShift dlam) :=
  kkGaugeJacobian_pullback D dlam

end GeneralRelativity.Modified.KaluzaKlein
