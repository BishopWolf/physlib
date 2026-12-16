/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.ManifoldInterface
public import PhyslibAlpha.Mathematics.Calculus.CoordDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!

# The constant-time chart slice and its induced spatial metric

## i. Overview

This file records the `t = 0` coordinate slice of a four-dimensional chart in the
current `SpaceTime 3` coordinate model, together with the spatial metric it
induces on the slice. The metric is represented as a `(0, 2)` Lorentz tensor field
with values in `ℝT[3, .down, .down]`: its spatial components are the chart
`g_{ij}` with time index fixed to `Sum.inl 0` and spatial indices `Sum.inr i`,
while time-containing components vanish. All regularity is componentwise
smoothness on the chart, not manifold Sobolev regularity.

## ii. Key results

- `spacetimeSlice` : the `t = 0` coordinate slice of `SpacetimeChart`.
- `ChartSpacetime.IsSmooth` : componentwise smoothness of the chart metric.
- `ChartSpacetime.spatialMetric`, `ChartSpacetime.spatialMetricField` : the
  spatial metric tensor induced at the chart origin and on the chart.
- `ChartSpacetime.spatialInverseMetric`, `ChartSpacetime.spatialInverseMetricField` :
  the corresponding tensor-valued inverse spatial metric.
- `ChartSpacetime.Isometry.spatialMetric_eq`,
  `ChartSpacetime.Isometry.spatialMetricField_eq` : chart isometries preserve
  the induced spatial metric tensor.
- `ChartSpacetime.Isometry.isSmooth_iff` : chart smoothness is an isometry
  invariant.
- `extrinsicDerivativeOf` : the momentum-constraint derivative table
  `dK_μij = ∂_μ K_ij` of a Lorentz-tensor extrinsic-curvature field on the chart.

## iii. Table of contents

- A. The chart slice and its induced metric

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

open scoped ContDiff SpaceTime

/-! ## A. The chart slice and its induced metric -/

/-- The `t = 0` coordinate slice of a four-dimensional chart in the current
`Fin 1 ⊕ Fin 3` coordinate ordering. -/
noncomputable def spacetimeSlice (x : Fin 3 → ℝ) : SpacetimeChart :=
  ⟨fun i => match i with
    | Sum.inl _ => 0
    | Sum.inr j => x j⟩

/-- The slice map is injective. -/
lemma spacetimeSlice_injective : Function.Injective spacetimeSlice := by
  intro x y hxy
  funext j
  have h := congrArg (fun v : SpacetimeChart => v (Sum.inr j)) hxy
  simpa [spacetimeSlice] using h

/-- The slice map is smooth as a map between chart coordinate spaces. -/
lemma contDiff_spacetimeSlice : ContDiff ℝ ∞ spacetimeSlice := by
  refine (Lorentz.Vector.contDiff_apply spacetimeSlice).mp ?_
  intro μ
  cases μ with
  | inl t =>
    simp only [spacetimeSlice]
    exact contDiff_const
  | inr j =>
    simp only [spacetimeSlice]
    fun_prop

/-- The slice map takes the origin of `ℝ³` to the origin of `SpacetimeChart`. -/
lemma spacetimeSlice_zero : spacetimeSlice (0 : Fin 3 → ℝ) = 0 := by
  apply Lorentz.Vector.ext_of_apply
  intro k
  cases k with
  | inl t => simp [spacetimeSlice]
  | inr j => simp [spacetimeSlice]

/-- Smoothness of the metric components in a chart. This is the chart-level
regularity input; it is stronger than, and not a substitute for, manifold
Sobolev regularity. -/
def _root_.GeneralRelativity.ChartSpacetime.IsSmooth (X : ChartSpacetime) : Prop :=
  ∀ i j : Fin 1 ⊕ Fin 3, ContDiff ℝ ∞ fun x : SpacetimeChart => X.coordinateMetric x i j

/-- The spatial metric field of a chart, represented as a `(0, 2)` Lorentz tensor
field with spatial components `g_{ij}` and vanishing time-containing components. -/
noncomputable def _root_.GeneralRelativity.ChartSpacetime.spatialMetricField
    (X : ChartSpacetime) : SpacetimeChart → ℝT[3, .down, .down] :=
  fun x => CoordinateMetric.covTensorOfComp fun μ ν =>
    match μ, ν with
    | Sum.inr i, Sum.inr j => X.coordinateMetric x (Sum.inr i) (Sum.inr j)
    | _, _ => 0

/-- The spatial metric tensor induced on the `t = 0` chart slice at the origin. -/
noncomputable def _root_.GeneralRelativity.ChartSpacetime.spatialMetric (X : ChartSpacetime) :
    ℝT[3, .down, .down] :=
  X.spatialMetricField 0

/-- The spatial metric field restricts to the previously defined slice metric at
the origin. -/
lemma _root_.GeneralRelativity.ChartSpacetime.spatialMetricField_zero (X : ChartSpacetime) :
    X.spatialMetricField 0 = X.spatialMetric := rfl

/-- The inverse spatial metric field of a chart, represented as a `(2, 0)` Lorentz
  tensor field with spatial components `g^{ij}` and vanishing time-containing components. -/
noncomputable def _root_.GeneralRelativity.ChartSpacetime.spatialInverseMetricField
    (X : ChartSpacetime) : SpacetimeChart → ℝT[3, .up, .up] :=
  fun x => CoordinateMetric.contraTensorOfComp fun μ ν =>
    match μ, ν with
    | Sum.inr i, Sum.inr j => X.coordinateInverseMetric x (Sum.inr i) (Sum.inr j)
    | _, _ => 0

/-- The inverse spatial metric tensor induced on the `t = 0` chart slice at the origin. -/
noncomputable def _root_.GeneralRelativity.ChartSpacetime.spatialInverseMetric
    (X : ChartSpacetime) : ℝT[3, .up, .up] :=
  X.spatialInverseMetricField 0

/-- The inverse spatial metric field restricts to the origin slice metric. -/
lemma _root_.GeneralRelativity.ChartSpacetime.spatialInverseMetricField_zero
    (X : ChartSpacetime) :
    X.spatialInverseMetricField 0 = X.spatialInverseMetric := rfl

/-- Two charts with equal coordinate metric components induce the same spatial
metric tensor field. -/
lemma _root_.GeneralRelativity.ChartSpacetime.spatialMetricField_eq_of_metric_eq
    {X Y : ChartSpacetime}
    (h : ∀ x (i j : Fin 1 ⊕ Fin 3), Y.coordinateMetric x i j = X.coordinateMetric x i j)
    (x : SpacetimeChart) :
    Y.spatialMetricField x = X.spatialMetricField x := by
  apply (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr.injective
  ext b
  simp only [ChartSpacetime.spatialMetricField, CoordinateMetric.covTensorOfComp_basis_repr]
  rcases b 0 with a | i <;> rcases b 1 with c | j <;> simp [h x]

/-- Smooth chart metrics restrict to smooth spatial metric components. -/
lemma _root_.GeneralRelativity.ChartSpacetime.spatialMetricField_contDiff (X : ChartSpacetime)
    (hX : X.IsSmooth) (i j : Fin 3) :
    ContDiff ℝ ∞ fun x : SpacetimeChart =>
      (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (X.spatialMetricField x) ![Sum.inr i, Sum.inr j] := by
  have hfun : (fun x : SpacetimeChart =>
      (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (X.spatialMetricField x) ![Sum.inr i, Sum.inr j]) =
      fun x => X.coordinateMetric x (Sum.inr i) (Sum.inr j) := by
    funext x
    simp [ChartSpacetime.spatialMetricField, CoordinateMetric.covTensorOfComp_basis_repr]
  rw [hfun]
  exact hX (Sum.inr i) (Sum.inr j)

namespace ChartSpacetime.Isometry

/-- An isometry preserves the spatial metric tensor induced on the slice. -/
lemma spatialMetric_eq {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y) :
    Y.spatialMetric = X.spatialMetric := by
  change Y.spatialMetricField 0 = X.spatialMetricField 0
  exact ChartSpacetime.spatialMetricField_eq_of_metric_eq
    (fun x i j => e.metric_pullback x i j) 0

/-- An isometry preserves the spatial metric tensor field on the chart. -/
lemma spatialMetricField_eq {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (x : SpacetimeChart) : Y.spatialMetricField x = X.spatialMetricField x :=
  ChartSpacetime.spatialMetricField_eq_of_metric_eq
    (fun x i j => e.metric_pullback x i j) x

/-- Chart smoothness is an isometry invariant. -/
lemma isSmooth_iff {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y) :
    Y.IsSmooth ↔ X.IsSmooth := by
  have hfun : ∀ i j : Fin 1 ⊕ Fin 3,
      (fun x : SpacetimeChart => Y.coordinateMetric x i j) =
        fun x => X.coordinateMetric x i j := by
    intro i j
    funext x
    exact e.metric_pullback x i j
  simp only [ChartSpacetime.IsSmooth, hfun]

end ChartSpacetime.Isometry

/-- The momentum-constraint derivative table `dK_μij = ∂_μ K_ij` derived from
an extrinsic-curvature tensor field on the chart. -/
noncomputable def extrinsicDerivativeOf
    (K : SpacetimeChart → ℝT[3, .down, .down]) (x : SpacetimeChart) :
    Fin 1 ⊕ Fin 3 → ℝT[3, .down, .down] :=
  fun μ => CoordinateMetric.covTensorOfComp fun i j =>
    ∂_ μ (fun y => (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
      (K y) ![i, j]) x

/-- A constant extrinsic curvature tensor has vanishing derived derivative table. -/
lemma extrinsicDerivativeOf_const (K : ℝT[3, .down, .down]) (x : SpacetimeChart)
    (μ : Fin 1 ⊕ Fin 3) :
    extrinsicDerivativeOf (fun _ => K) x μ = 0 := by
  apply (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr.injective
  ext b
  have hb : ![b 0, b 1] = b := by
    ext i; fin_cases i <;> rfl
  simp only [extrinsicDerivativeOf, CoordinateMetric.covTensorOfComp_basis_repr]
  rw [hb]
  rw [SpaceTime.deriv_const_at]
  rfl

end GeneralRelativity.InitialData
