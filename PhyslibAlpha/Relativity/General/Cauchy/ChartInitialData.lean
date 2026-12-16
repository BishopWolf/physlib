/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Cauchy.ChartSlice
public import PhyslibAlpha.Relativity.General.Cauchy.Basic

/-!

# Chart-level initial data

## i. Overview

This file connects a chart spacetime to the ADM `InitialData` structure using the
current `SpaceTime 3` Lorentz-tensor geometry. The induced spatial metric is read
from the chart metric through `ChartSpacetime.spatialMetric` and its tensor-valued
inverse through `ChartSpacetime.spatialInverseMetric`; no tensors are encoded as
matrices. Bundled chart data carry the time-indexed tensor-valued connection
`Γ : SpaceTime 3 → ChristoffelTensor`, the time-indexed rank-3 derivative tensor field
`dK : SpaceTime 3 → ℝT[3, .down, .down, .down]`, and the vacuum-constraint proof, together
with a predicate saying that the ADM metric is the chart-induced spatial metric.

## ii. Key results

- `ChartInitialData` : bundled ADM initial data on a chart slice.
- `ChartInitialData.ofSpatialMetric` : packaging from the extracted chart spatial metric.
- `ChartInitialData.constraintResidual` : the packaged Hamiltonian and momentum residuals.
- `ChartSpacetime.IsChartDevelopment` : the chart is a development of its initial data.
- `ChartSpacetime.Isometry` preservation of chart initial data and developments.
- `minkowskiChartInitialData` : the Minkowski chart instance.

## iii. Table of contents

- A. Bundled chart initial data
- B. Development and isometry transport
- C. Minkowski chart instance

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019,
  Ch. 4, p. 104. [ref: Carroll1997, p. 104]
* R. Arnowitt, S. Deser, and C. W. Misner, *The Dynamics of General
  Relativity*, arXiv:gr-qc/0405109, p. 1. [ref: ADM1962, p. 1]
-/

@[expose] public section

open GeneralRelativity
open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace GeneralRelativity.InitialData

/-! ## A. Bundled chart initial data -/

/-- ADM initial data on a chart slice, together with a time-indexed tensor-valued
connection field, the time-indexed momentum-constraint derivative tensor field, and a proof
that the vacuum constraints hold. -/
structure ChartInitialData (X : ChartSpacetime) where
  /-- The ADM spatial metric, curvature, and extrinsic-curvature data. -/
  data : InitialData
  /-- Time-indexed tensor-valued Christoffel connection used by the momentum constraint. -/
  Γ : SpaceTime 3 → ChristoffelTensor
  /-- Time-indexed rank-3 derivative tensor field `∂K` used by the momentum constraint. -/
  dK : SpaceTime 3 → ℝT[3, .down, .down, .down]
  /-- The vacuum constraint equations. -/
  vacuum : data.IsVacuumData Γ dK

/-- The ADM metric tensor of chart initial data is the spatial metric extracted from
the chart metric. -/
def _root_.GeneralRelativity.ChartSpacetime.IsInduced {X : ChartSpacetime}
    (D : ChartInitialData X) : Prop :=
  D.data.h = X.spatialMetric

/-- Package chart initial data whose ADM spatial metric is the extracted chart
spatial metric tensor. The vacuum proof remains an explicit input. -/
noncomputable def ChartInitialData.ofSpatialMetric
    (X : ChartSpacetime) (hinv : ℝT[3, .up, .up]) (R3 : RiemannTensor 3)
    (K : ℝT[3, .down, .down]) (Ksymm : {K | μ ν = K | ν μ}ᵀ)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (vacuum : (InitialData.mk X.spatialMetric hinv R3 K Ksymm).IsVacuumData Γ dK) :
    ChartInitialData X where
  data := InitialData.mk X.spatialMetric hinv R3 K Ksymm
  Γ := Γ
  dK := dK
  vacuum := vacuum

/-- The Hamiltonian residual of chart initial data. -/
lemma ChartInitialData.ham_zero {X : ChartSpacetime} (D : ChartInitialData X) :
    D.data.hamiltonianConstraint = 0 :=
  D.vacuum.1

/-- The momentum residual of chart initial data. -/
lemma ChartInitialData.mom_zero {X : ChartSpacetime} (D : ChartInitialData X) (i : Fin 3) :
    D.data.momentumConstraint D.Γ D.dK i = 0 :=
  D.vacuum.2 i

/-- Chart initial data satisfy the bundled vacuum predicate. -/
lemma ChartInitialData.isVacuumData {X : ChartSpacetime} (D : ChartInitialData X) :
    D.data.IsVacuumData D.Γ D.dK :=
  D.vacuum

/-- The Hamiltonian and momentum constraint residuals of chart initial data. -/
structure ConstraintResidual where
  /-- The Hamiltonian constraint residual. -/
  ham : ℝ
  /-- The momentum constraint residual as a spatial Lorentz vector. -/
  mom : Lorentz.Vector 3

/-- The constraint residual packaged from chart initial data. -/
noncomputable def ChartInitialData.constraintResidual
    {X : ChartSpacetime} (D : ChartInitialData X) : ConstraintResidual where
  ham := D.data.hamiltonianConstraint
  mom := ⟨fun μ => match μ with
    | Sum.inl _ => 0
    | Sum.inr i => D.data.momentumConstraint D.Γ D.dK i⟩

/-- The packaged Hamiltonian residual vanishes. -/
lemma ChartInitialData.constraintResidual_ham {X : ChartSpacetime} (D : ChartInitialData X) :
    D.constraintResidual.ham = 0 := by
  simpa [ChartInitialData.constraintResidual] using D.vacuum.1

/-- Every component of the packaged momentum residual vanishes. -/
lemma ChartInitialData.constraintResidual_mom {X : ChartSpacetime} (D : ChartInitialData X)
    (μ : Fin 1 ⊕ Fin 3) : D.constraintResidual.mom μ = 0 := by
  cases μ with
  | inl _ => simp [ChartInitialData.constraintResidual]
  | inr i => simpa [ChartInitialData.constraintResidual] using D.vacuum.2 i

/-- The whole constraint residual vanishes. -/
lemma ChartInitialData.constraintResidual_eq_zero {X : ChartSpacetime} (D : ChartInitialData X) :
    D.constraintResidual.ham = 0 ∧ ∀ μ, D.constraintResidual.mom μ = 0 :=
  ⟨D.constraintResidual_ham, D.constraintResidual_mom⟩

/-! ## B. Development and isometry transport -/

/-- A chart-level development relation: the chart-induced spatial metric is the ADM
metric of the initial data. -/
def _root_.GeneralRelativity.ChartSpacetime.IsChartDevelopment (X : ChartSpacetime)
    (D : ChartInitialData X) : Prop :=
  X.spatialMetric = D.data.h

/-- Chart initial data are carried across an isometry unchanged. -/
def ChartInitialData.transport {X Y : ChartSpacetime}
    (_e : ChartSpacetime.Isometry X Y) (D : ChartInitialData X) : ChartInitialData Y where
  data := D.data
  Γ := D.Γ
  dK := D.dK
  vacuum := D.vacuum

/-- Chart developments are invariant under chart isometries. -/
lemma chartDevelopment_iff_of_isometry {X Y : ChartSpacetime}
    (e : ChartSpacetime.Isometry X Y) (D : ChartInitialData X) :
    X.IsChartDevelopment D ↔ Y.IsChartDevelopment (D.transport e) := by
  unfold ChartSpacetime.IsChartDevelopment
  simp only [ChartInitialData.transport]
  rw [ChartSpacetime.Isometry.spatialMetric_eq e]

/-! ## C. Minkowski chart instance -/

/-- Flat tensor initial data whose induced metric and inverse metric are the
spatial-metric tensors extracted from the Minkowski chart. -/
noncomputable def minkowskiFlatInitialData : InitialData where
  h := minkowskiChart.spatialMetric
  hinv := minkowskiChart.spatialInverseMetric
  R3 := RiemannTensor.flat 3
  K := 0
  Ksymm := by simp

/-- The flat Minkowski initial data satisfy the Hamiltonian constraint. -/
lemma minkowskiFlatInitialData_hamiltonianConstraint :
    minkowskiFlatInitialData.hamiltonianConstraint = 0 := by
  rw [InitialData.hamiltonianConstraint_eq_ricciScalar_of_K_zero minkowskiFlatInitialData rfl]
  simp [InitialData.spatialRicciScalar, minkowskiFlatInitialData]

/-- The flat Minkowski initial data satisfy the momentum constraint with zero
connection field and zero derivative tensor field. -/
lemma minkowskiFlatInitialData_momentumConstraint (i : Fin 3) :
    minkowskiFlatInitialData.momentumConstraint
      (0 : SpaceTime 3 → ChristoffelTensor)
      (0 : SpaceTime 3 → ℝT[3, .down, .down, .down]) i = 0 := by
  apply InitialData.momentumConstraint_zero_of_covariantDeriv_zero
  intro μ a b
  simp [covariantDerivTensor2, tensorCovComp,
    CoordinateMetric.covTensorOfComp_basis_repr, minkowskiFlatInitialData]

/-- The Minkowski chart initial data, with the induced spatial metric, zero extrinsic
curvature, zero connection field, and zero derivative tensor field. -/
noncomputable def minkowskiChartInitialData : ChartInitialData minkowskiChart where
  data := minkowskiFlatInitialData
  Γ := 0
  dK := 0
  vacuum := ⟨minkowskiFlatInitialData_hamiltonianConstraint,
    minkowskiFlatInitialData_momentumConstraint⟩

/-- The Minkowski chart initial data are induced by the chart spatial metric. -/
lemma minkowskiChartInitialData_isInduced :
    minkowskiChart.IsInduced minkowskiChartInitialData := rfl

/-- The Minkowski chart is a development of its flat initial data. -/
lemma minkowskiChart_isChartDevelopment :
    minkowskiChart.IsChartDevelopment minkowskiChartInitialData := rfl

end GeneralRelativity.InitialData
