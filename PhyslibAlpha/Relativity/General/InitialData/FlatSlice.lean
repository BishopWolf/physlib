/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Cauchy.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic

/-!

# Flat ADM initial slice

Concrete vacuum ADM Cauchy data (`flatInitialData`) on flat Euclidean `ℝ³` represented by
tensors inside the current `SpaceTime 3` formalism.

## i. Overview

On the flat Euclidean spatial metric tensor `euclideanMetric3`, taking zero extrinsic curvature
gives the `t = 0` slice of Minkowski spacetime, which satisfies both the Hamiltonian and momentum
vacuum constraints identically.

## ii. Key results

- `euclideanMetric3`, `euclideanMetric3Inv`, `flatInitialData` : Euclidean 3-metric, its inverse,
  and Minkowski `t = 0` Cauchy data.
- `flatInitialData_hamiltonianConstraint_zero`, `flatInitialData_momentumConstraint_zero`,
  `flatInitialData_isVacuum` : verification that flat `ℝ³` with `K = 0` satisfies both vacuum
  constraints.

## iii. Table of contents

- A. Flat Euclidean Cauchy slice

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 10 (Sec. 10.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 21.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 4
  (https://arxiv.org/pdf/gr-qc/9712019#page=104). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity GeneralRelativity.InitialData
open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace GeneralRelativity.InitialData

/-! ## A. Flat Euclidean Cauchy slice -/

/-- The Euclidean covariant metric tensor `δ_{ij}` with spatial components on `Fin 3`. -/
noncomputable def euclideanMetric3 : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp fun μ ν => match μ, ν with
    | Sum.inr i, Sum.inr j => if i = j then 1 else 0
    | _, _ => 0

/-- The inverse Euclidean metric tensor `δ^{ij}` with spatial components on `Fin 3`. -/
noncomputable def euclideanMetric3Inv : ℝT[3, .up, .up] :=
  CoordinateMetric.contraTensorOfComp fun μ ν => match μ, ν with
    | Sum.inr i, Sum.inr j => if i = j then 1 else 0
    | _, _ => 0

/-- Flat space `ℝ³` with vanishing extrinsic curvature: the `t = 0` slice of Minkowski
spacetime. -/
noncomputable def flatInitialData : InitialData where
  h := euclideanMetric3
  hinv := euclideanMetric3Inv
  R3 := RiemannTensor.flat 3
  K := 0
  Ksymm := by simp

/-- The flat initial slice has vanishing Hamiltonian constraint. -/
lemma flatInitialData_hamiltonianConstraint_zero : flatInitialData.hamiltonianConstraint = 0 := by
  rw [InitialData.hamiltonianConstraint_eq_ricciScalar_of_K_zero flatInitialData rfl]
  simp [InitialData.spatialRicciScalar, flatInitialData]

/-- Zero extrinsic curvature has zero covariant derivative, so the flat slice satisfies the
momentum constraint. -/
lemma flatInitialData_momentumConstraint_zero :
    ∀ i, flatInitialData.momentumConstraint 0 (fun _ => 0) i = 0 := by
  apply InitialData.momentumConstraint_zero_of_covariantDeriv_zero
  intro μ i j
  simp [InitialData.covariantDerivTensor2, flatInitialData, tensorCovComp,
    CoordinateMetric.covTensorOfComp_basis_repr]

/-- Minkowski's initial slice satisfies both vacuum constraints. -/
lemma flatInitialData_isVacuum : flatInitialData.IsVacuumData 0 (fun _ => 0) :=
  ⟨flatInitialData_hamiltonianConstraint_zero, flatInitialData_momentumConstraint_zero⟩

end GeneralRelativity.InitialData
