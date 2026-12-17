/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Cauchy.ChartSlice
public import PhyslibAlpha.Relativity.General.Cauchy.Basic
public import PhyslibAlpha.Relativity.General.Cauchy.SpatialCurvature
public import PhyslibAlpha.Relativity.General.InitialData.FlatSlice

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
- `warpedSpatialMetric`, `warpedSpatialMetricInv`, `warpedSpatialRiemann`,
  `spatialRiemannTensorOf_warped_nonconstant` : a nonconstant warped metric and its curvature.
- `ManifoldSpacetime`, `ManifoldTransition`, `ManifoldInitialData` : global-chart manifold
  packaging of induced initial data and isometric transitions.

## iii. Table of contents

- A. Bundled chart initial data
- B. Development and isometry transport
- C. Minkowski chart instance
- D. Curvature and warped metric examples
- E. Manifold-level packaging

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019,
  Ch. 4, p. 104. [ref: Carroll1997, p. 104]
* R. Arnowitt, S. Deser, and C. W. Misner, *The Dynamics of General
  Relativity*, arXiv:gr-qc/0405109, p. 1. [ref: ADM1962, p. 1]
-/

@[expose] public section

open GeneralRelativity
open GeneralRelativity.CoordinateCurvature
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

/-! ## D. Curvature and warped metric examples -/

/-- Extensionality of bundled Riemann tensors through their standard-basis components. -/
lemma riemannTensor_ext {n : ℕ} {R S : RiemannTensor n}
    (h : ∀ i j k l : Fin 1 ⊕ Fin n, R.comp i j k l = S.comp i j k l) : R = S :=
  RiemannTensor.ext_comp h

/-- Symmetry of metric components is inherited from the metric tensor field. -/
lemma metricField_symm
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hh : ∀ (x : Fin 3 → ℝ) (i j : Fin 3),
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
      tensorCovComp (h x) (Sum.inr j) (Sum.inr i) :=
  hh x i j

/-- Inverse-metric contraction is inherited from the spatial tensor inverse. -/
lemma metricField_inv
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hInv : ∀ (x : Fin 3 → ℝ) (i j : Fin 3),
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
      tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
        if i = j then 1 else 0 :=
  hInv x i j

/-- Symmetry of the spatial Christoffel symbols in their lower indices. -/
lemma metricField_christoffel_symm
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hh : ∀ (x : Fin 3 → ℝ) (i j : Fin 3),
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (x : Fin 3 → ℝ) (k i j : Fin 3) :
    spatialChristoffelComp h hinv x k i j = spatialChristoffelComp h hinv x k j i := by
  unfold spatialChristoffelComp
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have h1 : coordDeriv i (fun y => tensorCovComp (h y) (Sum.inr j) (Sum.inr l)) x =
      coordDeriv i (fun y => tensorCovComp (h y) (Sum.inr l) (Sum.inr j)) x :=
    coordDeriv_congr i x (fun y => hh y j l)
  have h2 : coordDeriv j (fun y => tensorCovComp (h y) (Sum.inr i) (Sum.inr l)) x =
      coordDeriv j (fun y => tensorCovComp (h y) (Sum.inr l) (Sum.inr i)) x :=
    coordDeriv_congr j x (fun y => hh y i l)
  have h3 : coordDeriv l (fun y => tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x =
      coordDeriv l (fun y => tensorCovComp (h y) (Sum.inr j) (Sum.inr i)) x :=
    coordDeriv_congr l x (fun y => hh y i j)
  rw [h1, h2, h3]
  ring

/-- Differentiability of the spatial Christoffel symbols from `C²` metric components and
differentiable inverse components. -/
lemma differentiableAt_christoffel_of_contDiffAt_two
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (x : Fin 3 → ℝ)
    (hgC2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ =>
      tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)
    (hginvD : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ =>
      tensorContraComp (hinv y) (Sum.inr i) (Sum.inr j)) x)
    (k i j : Fin 3) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ => spatialChristoffelComp h hinv y k i j) x := by
  have hpdD : ∀ (μ a b : Fin 3), DifferentiableAt ℝ (fun y : Fin 3 → ℝ =>
      coordDeriv μ (fun z => tensorCovComp (h z) (Sum.inr a) (Sum.inr b)) y) x :=
    fun μ a b => coordDeriv_differentiableAt μ (hgC2 a b)
  have hterm : ∀ l : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ =>
      tensorContraComp (hinv y) (Sum.inr k) (Sum.inr l) *
        (coordDeriv i (fun z => tensorCovComp (h z) (Sum.inr j) (Sum.inr l)) y
          + coordDeriv j (fun z => tensorCovComp (h z) (Sum.inr i) (Sum.inr l)) y
          - coordDeriv l (fun z => tensorCovComp (h z) (Sum.inr i) (Sum.inr j)) y)) x :=
    fun l => (hginvD k l).mul (((hpdD i j l).add (hpdD j i l)).sub (hpdD l i j))
  unfold spatialChristoffelComp
  exact (DifferentiableAt.const_mul
    (DifferentiableAt.fun_sum fun l _ => hterm l) (1 / 2 : ℝ))

/-- Warped spatial metric tensor `dx₀² + (1 + x₀²)(dx₁² + dx₂²)`. -/
noncomputable def warpedSpatialMetric (x : Fin 3 → ℝ) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp fun μ ν =>
    match μ, ν with
    | Sum.inr i, Sum.inr j =>
        if i = j then (if i = 0 then 1 else 1 + (x 0) ^ 2) else 0
    | _, _ => 0

/-- Inverse of `warpedSpatialMetric`. -/
noncomputable def warpedSpatialMetricInv (x : Fin 3 → ℝ) : ℝT[3, .up, .up] :=
  CoordinateMetric.contraTensorOfComp fun μ ν =>
    match μ, ν with
    | Sum.inr i, Sum.inr j =>
        if i = j then (if i = 0 then 1 else (1 + (x 0) ^ 2)⁻¹) else 0
    | _, _ => 0

lemma warpedSpatialMetric_symm (x : Fin 3 → ℝ) (i j : Fin 3) :
    tensorCovComp (warpedSpatialMetric x) (Sum.inr i) (Sum.inr j) =
      tensorCovComp (warpedSpatialMetric x) (Sum.inr j) (Sum.inr i) := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [warpedSpatialMetric, hij, hji]

lemma warpedSpatialMetric_inv (x : Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k : Fin 3, tensorCovComp (warpedSpatialMetric x) (Sum.inr i) (Sum.inr k) *
      tensorContraComp (warpedSpatialMetricInv x) (Sum.inr k) (Sum.inr j)) =
        if i = j then 1 else 0 := by
  have hf : 1 + (x 0) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x 0)]
  fin_cases i <;> fin_cases j <;>
    simp [warpedSpatialMetric, warpedSpatialMetricInv, hf]

lemma warpedSpatialMetric_contDiffAt_two (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ =>
      tensorCovComp (warpedSpatialMetric y) (Sum.inr i) (Sum.inr j)) 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · have hfun : (fun y : Fin 3 → ℝ =>
          tensorCovComp (warpedSpatialMetric y) (Sum.inr i) (Sum.inr i)) =
          fun _ => (1 : ℝ) := by
        funext y
        simp [warpedSpatialMetric, hi]
      rw [hfun]
      exact contDiffAt_const
    · have hfun : (fun y : Fin 3 → ℝ =>
          tensorCovComp (warpedSpatialMetric y) (Sum.inr i) (Sum.inr i)) =
          fun y => 1 + (y 0) ^ 2 := by
        funext y
        simp [warpedSpatialMetric, hi]
      rw [hfun]
      fun_prop
  · have hfun : (fun y : Fin 3 → ℝ =>
        tensorCovComp (warpedSpatialMetric y) (Sum.inr i) (Sum.inr j)) =
        fun _ => (0 : ℝ) := by
      funext y
      simp [warpedSpatialMetric, hij]
    rw [hfun]
    exact contDiffAt_const

/-- The derived Riemann tensor of the nonconstant warped metric. -/
noncomputable def warpedSpatialRiemann : RiemannTensor 3 :=
  spatialRiemannTensorOf (fun y => warpedSpatialMetric y)
    (fun y => warpedSpatialMetricInv y)
    (fun y => warpedSpatialMetric_symm y)
    (fun y => warpedSpatialMetric_inv y) 0
    (fun i j => warpedSpatialMetric_contDiffAt_two i j)

lemma warpedChristoffel_011 (x : Fin 3 → ℝ) :
    spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv x 0 1 1 = -x 0 := by
  have hderiv : coordDeriv 0 (fun y : Fin 3 → ℝ => 1 + (y 0) ^ 2) x = 2 * x 0 := by
    apply coordDeriv_of_hasDerivAt
    have h : (fun s : ℝ => 1 + (Function.update x 0 s) 0 ^ 2) =
        fun s : ℝ => 1 + s ^ 2 := by
      funext s
      simp
    rw [h]
    convert (hasDerivAt_const (x 0) (1 : ℝ)).add (hasDerivAt_pow 2 (x 0)) using 1
    ring
  simp only [spatialChristoffelComp, warpedSpatialMetric, warpedSpatialMetricInv]
  simp [hderiv, coordDeriv_const]

lemma warpedChristoffel_001 (x : Fin 3 → ℝ) :
    spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv x 0 0 1 = 0 := by
  simp only [spatialChristoffelComp, warpedSpatialMetric, warpedSpatialMetricInv]
  simp [coordDeriv_const]

lemma warpedChristoffel_zero (x : Fin 3 → ℝ) (hx : x = 0) :
    ∀ k i j : Fin 3,
      spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv x k i j = 0 := by
  subst hx
  have hderiv : coordDeriv 0 (fun y : Fin 3 → ℝ => 1 + (y 0) ^ 2) 0 = 0 := by
    apply coordDeriv_of_hasDerivAt
    have h : (fun s : ℝ => 1 + (Function.update (0 : Fin 3 → ℝ) 0 s) 0 ^ 2) =
        fun s : ℝ => 1 + s ^ 2 := by
      funext s
      simp
    rw [h]
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ)) using 1
    ring
  have hderiv1 : coordDeriv 1 (fun y : Fin 3 → ℝ => 1 + (y 0) ^ 2) 0 = 0 := by
    apply coordDeriv_const_slice 1 (c := 1 + ((0 : Fin 3 → ℝ) 0) ^ 2)
    intro s
    simp
  have hderiv2 : coordDeriv 2 (fun y : Fin 3 → ℝ => 1 + (y 0) ^ 2) 0 = 0 := by
    apply coordDeriv_const_slice 2 (c := 1 + ((0 : Fin 3 → ℝ) 0) ^ 2)
    intro s
    simp
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [spatialChristoffelComp, warpedSpatialMetric, warpedSpatialMetricInv,
      hderiv, hderiv1, hderiv2, coordDeriv_const]

lemma warpedRiemann_0101 :
    spatialRiemannOf warpedSpatialMetric warpedSpatialMetricInv 0 0 1 0 1 = -1 := by
  have h1 : coordDeriv 0
      (fun y => spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv y 0 1 1)
        0 = -1 := by
    rw [coordDeriv_congr 0 (x := 0)
      (f := fun y => spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv y 0 1 1)
      (g := fun y : Fin 3 → ℝ => -y 0) (fun y => warpedChristoffel_011 y)]
    have hslice : (fun s : ℝ =>
        (fun y : Fin 3 → ℝ => -y 0) (Function.update (0 : Fin 3 → ℝ) 0 s)) =
        fun s : ℝ => -s := by
      funext s; simp
    rw [coordDeriv_eq_of_slice_eq hslice]
    simp
  have h2 : coordDeriv 1
      (fun y => spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv y 0 0 1)
        0 = 0 := by
    rw [coordDeriv_congr 1 (x := 0)
      (f := fun y => spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv y 0 0 1)
      (g := fun _ : Fin 3 → ℝ => (0 : ℝ)) (fun y => warpedChristoffel_001 y)]
    exact coordDeriv_const 1 0 0
  have h3 : (∑ l : Fin 3,
      (spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv 0 0 0 l *
        spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv 0 l 1 1 -
      spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv 0 0 1 l *
        spatialChristoffelComp warpedSpatialMetric warpedSpatialMetricInv 0 l 0 1)) = 0 := by
    have hz := warpedChristoffel_zero 0 rfl
    simp [hz]
  simp only [spatialRiemannOf, h1, h2, h3]
  ring

/-- The nonconstant warped metric gives nonzero derived curvature: `R_{0101} = -1`. -/
lemma spatialRiemannTensorOf_warped_nonconstant :
    warpedSpatialRiemann.comp (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) = -1 := by
  rw [warpedSpatialRiemann]
  rw [spatialRiemannTensorOf_comp_spatial]
  change (∑ e : Fin 3, tensorCovComp (warpedSpatialMetric 0) (Sum.inr 0) (Sum.inr e) *
    spatialRiemannOf warpedSpatialMetric warpedSpatialMetricInv 0 e 1 0 1) = -1
  rw [Fin.sum_univ_three]
  simp [warpedSpatialMetric, warpedRiemann_0101]

lemma minkowskiChart_spatialMetric :
    minkowskiChart.spatialMetric = -euclideanMetric3 := by
  apply (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr.injective
  ext b
  simp only [ChartSpacetime.spatialMetric, ChartSpacetime.spatialMetricField,
    map_neg, CoordinateMetric.covTensorOfComp_basis_repr, euclideanMetric3]
  simp only [ChartSpacetime.coordinateMetric, minkowskiChart, CoordinateMetric.minkowski,
    CoordinateMetric.const, CoordinateMetric.ofInvLeft, CoordinateMetric.gComp,
    realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]
  rcases h0 : b 0 with t | i
  · rcases h1 : b 1 with s | j
    · simp [h0, h1]
    · simp [h0, h1]
  · rcases h1 : b 1 with s | j
    · simp [h0, h1]
    · by_cases hij : i = j
      · subst hij
        simp [h0, h1, minkowskiMatrix.inr_i_inr_i]
      · simp [h0, h1, minkowskiMatrix.off_diag_zero, hij]


/-! ## E. Manifold-level packaging -/

/-- Chart initial data whose curvature and derivative table are supplied as bundled tensors.
The vacuum proof remains an explicit input: this constructor packages data, it does not solve
the constraints. -/
noncomputable def ChartInitialData.ofDerivedData
    (X : ChartSpacetime)
    (h : ℝT[3, .down, .down]) (hinv : ℝT[3, .up, .up])
    (K : ℝT[3, .down, .down]) (Ksymm : {K | μ ν = K | ν μ}ᵀ)
    (R3 : RiemannTensor 3)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (vacuum : (InitialData.mk h hinv R3 K Ksymm).IsVacuumData Γ dK) :
    ChartInitialData X where
  data := InitialData.mk h hinv R3 K Ksymm
  Γ := Γ
  dK := dK
  vacuum := vacuum

/-- Chart initial data whose spatial Riemann tensor is derived from a field of spatial metric
tensors and whose curved derivative table and connection are supplied explicitly. -/
noncomputable def ChartInitialData.ofFields
    (X : ChartSpacetime) (M : ℝT[3, .down, .down]) (Minv : ℝT[3, .up, .up])
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (K : (Fin 3 → ℝ) → ℝT[3, .down, .down]) (x : Fin 3 → ℝ)
    (hgSymm : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h y) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h y) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h y) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv y) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (hgC2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ =>
      tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)
    (Ksymm : {K x | μ ν = K x | ν μ}ᵀ)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (vacuum : (InitialData.mk M Minv
      (spatialRiemannTensorOf h hinv hgSymm hInv x hgC2)
      (K x) Ksymm).IsVacuumData Γ dK) :
    ChartInitialData X :=
  ChartInitialData.ofDerivedData X M Minv
    (K x) Ksymm (spatialRiemannTensorOf h hinv hgSymm hInv x hgC2) Γ dK vacuum

/-- Chart initial data whose spatial metric, curvature and extrinsic curvature are derived from
fields of spatial tensors; the vacuum proof and connection data remain explicit. -/
noncomputable def ChartInitialData.ofChartData
    (X : ChartSpacetime)
    (M : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (Minv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (K : (Fin 3 → ℝ) → ℝT[3, .down, .down]) (x : Fin 3 → ℝ)
    (hgSymm : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (M y) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (M y) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (M y) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (Minv y) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (hgC2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ =>
      tensorCovComp (M y) (Sum.inr i) (Sum.inr j)) x)
    (Ksymm : {K x | μ ν = K x | ν μ}ᵀ)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (vacuum : (InitialData.mk (M x) (Minv x)
      (spatialRiemannTensorOf M Minv hgSymm hInv x hgC2)
      (K x) Ksymm).IsVacuumData Γ dK) :
    ChartInitialData X :=
  ChartInitialData.ofFields X (M x) (Minv x) M Minv K x hgSymm hInv hgC2 Ksymm Γ dK vacuum

/-- Chart-level regularity of initial data: the chart metric is componentwise smooth. -/
structure ChartInitialData.Regular {X : ChartSpacetime} (D : ChartInitialData X) : Prop where
  /-- The chart metric components are smooth. -/
  metric_smooth : X.IsSmooth

/-- Chart initial data with a smooth chart metric are regular. -/
lemma ChartInitialData.regular {X : ChartSpacetime} (D : ChartInitialData X)
    (hX : X.IsSmooth) : D.Regular where
  metric_smooth := hX

/-- The Minkowski chart metric is smooth. -/
lemma minkowskiChart_isSmooth : minkowskiChart.IsSmooth := by
  intro i j
  have h : (fun x : SpacetimeChart => minkowskiChart.coordinateMetric x i j) =
      fun _ => minkowskiMatrix i j := by
    funext x
    simp [ChartSpacetime.coordinateMetric, minkowskiChart, CoordinateMetric.gComp,
      CoordinateMetric.minkowski, CoordinateMetric.const, CoordinateMetric.ofInvLeft,
      realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]
  rw [h]
  exact contDiff_const

/-- The induced spatial metric on the Minkowski slice is the metric carried by the flat chart
initial data. -/
lemma minkowskiChartInitialData_metric :
    minkowskiChartInitialData.data.h = minkowskiChart.spatialMetric := rfl

/-- The flat Minkowski chart instance has vanishing Hamiltonian constraint. -/
lemma minkowskiChartInitialData_ham_zero :
    minkowskiChartInitialData.data.hamiltonianConstraint = 0 :=
  minkowskiChartInitialData.ham_zero

/-- The Minkowski chart initial data are regular. -/
lemma minkowskiChartInitialData_regular :
    minkowskiChartInitialData.Regular :=
  ChartInitialData.regular minkowskiChartInitialData minkowskiChart_isSmooth

/-- The Minkowski chart has vanishing constraint residual. -/
lemma minkowskiChartInitialData_constraintResidual_eq_zero :
    minkowskiChartInitialData.constraintResidual.ham = 0 ∧
      ∀ μ : Fin 1 ⊕ Fin 3, minkowskiChartInitialData.constraintResidual.mom μ = 0 :=
  minkowskiChartInitialData.constraintResidual_eq_zero

/-- The Minkowski chart data reconstructed through the derived curvature and momentum
constructors. -/
noncomputable def minkowskiChartInitialDataDerived : ChartInitialData minkowskiChart :=
  ChartInitialData.ofDerivedData minkowskiChart
    minkowskiChart.spatialMetric minkowskiChart.spatialInverseMetric
    0 (by simp) (RiemannTensor.flat 3) 0 0
    minkowskiChartInitialData.vacuum

/-- Chart-level ADM data of a spacetime read in a single global chart, together with the
smoothness certificate for that chart. The `Manifold` in the name refers to this global chart
scope only: the type is not a smooth manifold, and no gluing of charts is asserted. -/
structure ManifoldSpacetime where
  /-- The underlying smooth chart spacetime. -/
  smoothChart : SmoothChartSpacetime
  /-- The chart metric is smooth. -/
  metric_smooth : smoothChart.toChartSpacetime.IsSmooth

namespace ManifoldSpacetime

/-- The chart spacetime read by the manifold interface. -/
def chartSpacetime (X : ManifoldSpacetime) : ChartSpacetime :=
  X.smoothChart.toChartSpacetime

lemma chartSpacetime_def (X : ManifoldSpacetime) :
    X.chartSpacetime = X.smoothChart.toChartSpacetime := rfl

end ManifoldSpacetime

/-- An isometric transition between the global charts of two manifold spacetimes. -/
abbrev ManifoldTransition (X Y : ManifoldSpacetime) :=
  ChartSpacetime.Isometry X.chartSpacetime Y.chartSpacetime

namespace ManifoldTransition

/-- The identity transition. -/
def refl (X : ManifoldSpacetime) : ManifoldTransition X X :=
  ChartSpacetime.Isometry.refl X.chartSpacetime

/-- The inverse of a chart transition. -/
def symm {X Y : ManifoldSpacetime} (e : ManifoldTransition X Y) :
    ManifoldTransition Y X :=
  ChartSpacetime.Isometry.symm e

/-- Composition of chart transitions. -/
def trans {X Y Z : ManifoldSpacetime} (e : ManifoldTransition X Y)
    (f : ManifoldTransition Y Z) : ManifoldTransition X Z :=
  ChartSpacetime.Isometry.trans e f

/-- A chart transition preserves the spatial metric induced at the coordinate origin. -/
lemma spatialMetric_eq {X Y : ManifoldSpacetime} (e : ManifoldTransition X Y) :
    Y.chartSpacetime.spatialMetric = X.chartSpacetime.spatialMetric :=
  ChartSpacetime.Isometry.spatialMetric_eq e

/-- A chart transition preserves all covariant coordinate metric components. -/
lemma coordinateMetric_eq {X Y : ManifoldSpacetime} (e : ManifoldTransition X Y)
    (x : SpacetimeChart) :
    Y.chartSpacetime.coordinateMetric x = X.chartSpacetime.coordinateMetric x :=
  ChartSpacetime.Isometry.coordinateMetric_eq e x

/-- A chart transition preserves all inverse coordinate metric components. -/
lemma coordinateInverseMetric_eq {X Y : ManifoldSpacetime}
    (e : ManifoldTransition X Y) (x : SpacetimeChart) :
    Y.chartSpacetime.coordinateInverseMetric x =
      X.chartSpacetime.coordinateInverseMetric x :=
  ChartSpacetime.Isometry.coordinateInverseMetric_eq e x

/-- A chart transition preserves the induced spatial metric field at every point of the
`t = 0` slice. -/
lemma spatialMetricField_eq {X Y : ManifoldSpacetime} (e : ManifoldTransition X Y)
    (y : SpacetimeChart) :
    Y.chartSpacetime.spatialMetricField y =
      X.chartSpacetime.spatialMetricField y :=
  ChartSpacetime.Isometry.spatialMetricField_eq e y

end ManifoldTransition

/-- Chart-level ADM initial data packaged against a `ManifoldSpacetime`. -/
structure ManifoldInitialData (X : ManifoldSpacetime) where
  /-- The underlying chart initial data. -/
  data : ChartInitialData X.chartSpacetime

namespace ManifoldInitialData

/-- The ADM metric equals the spatial metric induced by the chart metric. -/
def IsInduced {X : ManifoldSpacetime} (D : ManifoldInitialData X) : Prop :=
  D.data.data.h = X.chartSpacetime.spatialMetric

/-- Induced manifold initial data agree under a chart transition when their derived spatial
curvature, extrinsic curvature and momentum derivative agree. -/
structure IsCompatible {X Y : ManifoldSpacetime} (e : ManifoldTransition X Y)
    (D : ManifoldInitialData X) (E : ManifoldInitialData Y) : Prop where
  /-- The first data set is induced by its chart metric. -/
  left_induced : D.IsInduced
  /-- The second data set is induced by its chart metric. -/
  right_induced : E.IsInduced
  /-- The derived spatial Riemann tensors agree. -/
  curvature_eq : D.data.data.R3 = E.data.data.R3
  /-- The extrinsic curvatures agree. -/
  extrinsic_eq : D.data.data.K = E.data.data.K
  /-- The momentum-constraint derivatives agree. -/
  derivative_eq : D.data.dK = E.data.dK

/-- Compatible data have the same induced ADM metric tensor. -/
lemma IsCompatible.metric_eq {X Y : ManifoldSpacetime} {e : ManifoldTransition X Y}
    {D : ManifoldInitialData X} {E : ManifoldInitialData Y}
    (h : IsCompatible e D E) :
    D.data.data.h = E.data.data.h := by
  calc
    D.data.data.h = X.chartSpacetime.spatialMetric := h.left_induced
    _ = Y.chartSpacetime.spatialMetric := (e.spatialMetric_eq).symm
    _ = E.data.data.h := h.right_induced.symm

/-- Transition compatibility is reflexive on induced data. -/
lemma IsCompatible.refl {X : ManifoldSpacetime} (D : ManifoldInitialData X)
    (hD : D.IsInduced) :
    IsCompatible (ManifoldTransition.refl X) D D where
  left_induced := hD
  right_induced := hD
  curvature_eq := rfl
  extrinsic_eq := rfl
  derivative_eq := rfl

/-- Transition compatibility is symmetric. -/
lemma IsCompatible.symm {X Y : ManifoldSpacetime} {e : ManifoldTransition X Y}
    {D : ManifoldInitialData X} {E : ManifoldInitialData Y}
    (h : IsCompatible e D E) :
    IsCompatible (ManifoldTransition.symm e) E D where
  left_induced := h.right_induced
  right_induced := h.left_induced
  curvature_eq := h.curvature_eq.symm
  extrinsic_eq := h.extrinsic_eq.symm
  derivative_eq := h.derivative_eq.symm

/-- Transition compatibility is transitive. -/
lemma IsCompatible.trans {X Y Z : ManifoldSpacetime}
    {e : ManifoldTransition X Y} {f : ManifoldTransition Y Z}
    {D : ManifoldInitialData X} {E : ManifoldInitialData Y}
    {F : ManifoldInitialData Z}
    (hDE : IsCompatible e D E) (hEF : IsCompatible f E F) :
    IsCompatible (ManifoldTransition.trans e f) D F where
  left_induced := hDE.left_induced
  right_induced := hEF.right_induced
  curvature_eq := hDE.curvature_eq.trans hEF.curvature_eq
  extrinsic_eq := hDE.extrinsic_eq.trans hEF.extrinsic_eq
  derivative_eq := hDE.derivative_eq.trans hEF.derivative_eq

/-- Construct manifold-level data whose `R3` is derived from a field of spatial metric
tensors. -/
noncomputable def ofChartData
    (X : ManifoldSpacetime)
    (M : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (Minv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (K : (Fin 3 → ℝ) → ℝT[3, .down, .down]) (x : Fin 3 → ℝ)
    (hgSymm : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (M y) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (M y) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (M y) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (Minv y) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (hgC2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ =>
      tensorCovComp (M y) (Sum.inr i) (Sum.inr j)) x)
    (Ksymm : {K x | μ ν = K x | ν μ}ᵀ)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (vacuum : (InitialData.mk (M x) (Minv x)
      (spatialRiemannTensorOf M Minv hgSymm hInv x hgC2)
      (K x) Ksymm).IsVacuumData Γ dK) :
    ManifoldInitialData X :=
  ⟨ChartInitialData.ofChartData X.chartSpacetime M Minv K x hgSymm hInv hgC2
    Ksymm Γ dK vacuum⟩

/-- Manifold-level data inherit chart regularity from the smoothness certificate. -/
lemma regular {X : ManifoldSpacetime} (D : ManifoldInitialData X) :
    D.data.Regular :=
  ChartInitialData.regular D.data X.metric_smooth

/-- Manifold-level data have vanishing Hamiltonian residual. -/
lemma ham_zero {X : ManifoldSpacetime} (D : ManifoldInitialData X) :
    D.data.data.hamiltonianConstraint = 0 :=
  D.data.ham_zero

/-- Manifold-level data have vanishing momentum residual. -/
lemma mom_zero {X : ManifoldSpacetime} (D : ManifoldInitialData X) (i : Fin 3) :
    D.data.data.momentumConstraint D.data.Γ D.data.dK i = 0 :=
  D.data.mom_zero i

/-- Manifold-level data satisfy the vacuum constraints. -/
lemma isVacuumData {X : ManifoldSpacetime} (D : ManifoldInitialData X) :
    D.data.data.IsVacuumData D.data.Γ D.data.dK :=
  D.data.isVacuumData

/-- Manifold-level data have zero constraint residual. -/
lemma constraintResidual_eq_zero {X : ManifoldSpacetime} (D : ManifoldInitialData X) :
    D.data.constraintResidual.ham = 0 ∧
      ∀ μ : Fin 1 ⊕ Fin 3, D.data.constraintResidual.mom μ = 0 :=
  D.data.constraintResidual_eq_zero

end ManifoldInitialData

/-- Minkowski as a global-chart manifold interface. -/
noncomputable def minkowskiManifold : ManifoldSpacetime where
  smoothChart := minkowskiSmoothChart
  metric_smooth := minkowskiChart_isSmooth

/-- The Minkowski manifold-level initial data, using the derived chart data. -/
noncomputable def minkowskiManifoldInitialData : ManifoldInitialData minkowskiManifold :=
  ⟨minkowskiChartInitialDataDerived⟩

/-- The Minkowski manifold data are induced by the Minkowski chart metric. -/
lemma minkowskiManifoldInitialData_isInduced :
    ManifoldInitialData.IsInduced minkowskiManifoldInitialData := rfl

/-- The Minkowski manifold data are compatible with themselves under the identity chart
transition. -/
lemma minkowskiManifoldInitialData_isCompatible :
    ManifoldInitialData.IsCompatible
      (ManifoldTransition.refl minkowskiManifold)
      minkowskiManifoldInitialData minkowskiManifoldInitialData :=
  ManifoldInitialData.IsCompatible.refl minkowskiManifoldInitialData
    minkowskiManifoldInitialData_isInduced


end GeneralRelativity.InitialData
