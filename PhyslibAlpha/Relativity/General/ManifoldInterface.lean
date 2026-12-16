/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!

# Chart-level spacetime interface

The chart-level interface for spacetime metrics, causal structure and isometries.

## i. Overview

This file provides the chart-level interface supported by the current
component-based development: a spacetime chart domain, a coordinate metric,
the coordinate connection and curvature, chart causal classification, and a
coordinate covariant derivative. It proves torsion-freeness and Minkowski
metric compatibility. It does not claim a smooth manifold, a general
Levi-Civita compatibility theorem, or global causality; those remain outside
this chart interface.

The point of the interface is to give the later layers a concrete type to extend,
with Minkowski spacetime as its first instance.

## ii. Key results

- `ChartSpacetime`, `minkowskiChart` : the chart domain and its Minkowski
  instance.
- `ChartSpacetime.christoffel`, `ChartSpacetime.riemann` : the coordinate
  connection and curvature pipeline on a chart.
- `ChartSpacetime.IsCauchySurface`, `ChartSpacetime.IsGloballyHyperbolic`,
  `minkowskiChart_globallyHyperbolic` : chart causal classification and the
  Minkowski instance.
- `ChartSpacetime.Isometry`, `ChartSpacetime.Embedding`,
  `ChartSpacetime.IsIsometric` : chart-level isometry and embedding API with
  identity, inverse and composition lemmas.
- `PartialChartSpacetime`, `PartialChartSpacetime.IsSmooth` : chart-level
  spacetime on a restricted open domain with a smoothness certificate.
- `PartialChartTransition`, `PartialChartTransition.refl` : isometric overlap
  certificate between partial charts (open overlap, smooth transition map,
  metric pullback through a linear map on Lorentz tangent vectors) with the
  identity instance.

## iii. Table of contents

- A. Chart spacetime and the Minkowski model
- B. Partial charts on restricted domains
- C. Coordinate connection and curvature
- D. Chart causal classification
- E. Covariant derivatives and the Levi-Civita property
- F. Mathlib charted-manifold bridge and global hyperbolicity
- G. Chart-level isometries and embeddings

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019,
  §3.2, pp. 58 and 72–73. [ref: Carroll1997]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*,
  Ch. 3. [ref: oneill_1983_semi_riemannian]

-/
@[expose] public section

open GeneralRelativity CoordinateMetric SpaceTime

open scoped ContDiff SpaceTime

namespace GeneralRelativity

/-! ## A. Chart spacetime and the Minkowski model -/

/-- The coordinate model for a four-dimensional chart. -/
abbrev SpacetimeChart : Type := SpaceTime 3

/-- A chart domain with a coordinate metric field.  This is the chart-level
starting point for the manifold layer, not a smooth manifold: `chart` is a
global equivalence, and no smoothness of the metric is asserted. -/
structure ChartSpacetime where
  /-- The underlying chart domain. -/
  carrier : Type
  /-- The topology carried by the domain. -/
  topology : TopologicalSpace carrier
  /-- A global chart equivalence to `SpaceTime 3`. -/
  chart : carrier ≃ SpacetimeChart
  /-- The coordinate metric field in the chart. -/
  metric : CoordinateMetric 3
  /-- The metric is regular on the whole chart. -/
  metric_domain : metric.domain = Set.univ

/-- Minkowski spacetime as a chart domain. -/
noncomputable def minkowskiChart : ChartSpacetime where
  carrier := SpacetimeChart
  topology := inferInstance
  chart := Equiv.refl SpacetimeChart
  metric := CoordinateMetric.minkowski 3
  metric_domain := rfl

/-! ## B. Partial charts on restricted domains -/

/-- A chart-level spacetime interface on a restricted, open subset of
`SpacetimeChart`.  Unlike `ChartSpacetime`, whose `chart` is a global
equivalence to all of `SpaceTime 3`, a partial chart is defined only on its
`domain`; the metric and its coordinate representatives are supplied there. -/
structure PartialChartSpacetime where
  /-- The open subset of `SpacetimeChart` on which the chart is defined. -/
  domain : Set SpacetimeChart
  /-- The chart domain is open. -/
  domain_open : IsOpen domain
  /-- The coordinate metric field on the chart. -/
  metric : CoordinateMetric 3

/-- The covariant metric components read on the partial chart domain. -/
noncomputable def PartialChartSpacetime.coordinateMetric (X : PartialChartSpacetime)
    (x : SpacetimeChart) (_hx : x ∈ X.domain) (i j : Fin 1 ⊕ Fin 3) : ℝ :=
  X.metric.gComp x i j

/-- The inverse metric components read on the partial chart domain. -/
noncomputable def PartialChartSpacetime.coordinateInverseMetric
    (X : PartialChartSpacetime) (x : SpacetimeChart) (_hx : x ∈ X.domain)
    (i j : Fin 1 ⊕ Fin 3) : ℝ :=
  X.metric.ginvComp x i j

/-- Smoothness of a partial chart: every metric component is `C^∞` on the
chart domain. -/
def PartialChartSpacetime.IsSmooth (X : PartialChartSpacetime) : Prop :=
  ∀ i j : Fin 1 ⊕ Fin 3, ∃ f : SpacetimeChart → ℝ,
    ContDiffOn ℝ ∞ f X.domain ∧
      ∀ (x : SpacetimeChart) (hx : x ∈ X.domain),
        f x = X.coordinateMetric x hx i j

/-- An isometric overlap between two partial charts: an open overlap set with
a smooth transition map under which the source metric is the pullback of the
target metric through a linear map on Lorentz tangent vectors. This is the
chart-patching certificate for partial charts: it records that two coordinate
descriptions agree where they overlap, without claiming a geometric manifold
amalgamation. -/
structure PartialChartTransition (X Y : PartialChartSpacetime) where
  /-- The open overlap set, contained in the source domain. -/
  overlap : Set SpacetimeChart
  /-- The overlap is open. -/
  overlap_open : IsOpen overlap
  /-- The overlap lies in the source chart domain. -/
  overlap_subset : overlap ⊆ X.domain
  /-- The transition map into target coordinates. -/
  toFun : SpacetimeChart → SpacetimeChart
  /-- The transition map is smooth on the overlap. -/
  smooth : ContDiffOn ℝ ∞ toFun overlap
  /-- The transition map lands in the target domain. -/
  maps_into : ∀ x ∈ overlap, toFun x ∈ Y.domain
  /-- The linear map on Lorentz tangent vectors induced by the transition. -/
  jacobian : SpacetimeChart → SpacetimeChart →L[ℝ] SpacetimeChart
  /-- The source metric is the pullback of the target metric through the
  transition's linear map on Lorentz tangent vectors. -/
  metric_pullback : ∀ x (_hx : x ∈ overlap) (μ ν : Fin 1 ⊕ Fin 3),
    X.metric.gComp x μ ν =
      ∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
        Y.metric.gComp (toFun x) a b *
          (jacobian x (Lorentz.Vector.basis μ)) a *
          (jacobian x (Lorentz.Vector.basis ν)) b

namespace PartialChartTransition

/-- The identity transition on a partial chart. -/
noncomputable def refl (X : PartialChartSpacetime) : PartialChartTransition X X where
  overlap := X.domain
  overlap_open := X.domain_open
  overlap_subset := Set.Subset.rfl
  toFun := id
  smooth := contDiffOn_id
  maps_into := fun x hx => hx
  jacobian := fun _ => ContinuousLinearMap.id ℝ SpacetimeChart
  metric_pullback := by
    intro x _ μ ν
    simp [CoordinateMetric.gComp, Lorentz.Vector.basis_apply]

end PartialChartTransition

/-! ## C. Coordinate connection and curvature -/

/-- The Minkowski chart carries the Minkowski metric everywhere. -/
lemma minkowskiChart_metric (x : SpacetimeChart) :
    minkowskiChart.metric.gComp x = (CoordinateMetric.minkowski 3).gComp x := rfl

/-- The Minkowski chart is the identity chart. -/
lemma minkowskiChart_chart (x : SpacetimeChart) :
    minkowskiChart.chart x = x := rfl

/-- The covariant metric components read in the chosen chart. -/
noncomputable def ChartSpacetime.coordinateMetric (X : ChartSpacetime) :
    SpacetimeChart → Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ :=
  fun x i j => X.metric.gComp x i j

/-- The inverse metric components read in the chosen chart. -/
noncomputable def ChartSpacetime.coordinateInverseMetric (X : ChartSpacetime) :
    SpacetimeChart → Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ :=
  fun x i j => X.metric.ginvComp x i j

/-- Chart Christoffel symbols computed from the coordinate metric. -/
noncomputable def ChartSpacetime.christoffel (X : ChartSpacetime)
    (x : SpacetimeChart) (k i j : Fin 1 ⊕ Fin 3) : ℝ :=
  X.metric.christoffel x k i j

/-- Chart Riemann curvature computed from the coordinate metric. -/
noncomputable def ChartSpacetime.riemann (X : ChartSpacetime)
    (x : SpacetimeChart) (ρ σ μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  X.metric.riemannComp x ρ σ μ ν

/-- Chart Ricci tensor computed from the coordinate metric. -/
noncomputable def ChartSpacetime.ricci (X : ChartSpacetime)
    (x : SpacetimeChart) (σ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  X.metric.ricciComp x σ ν

/-- Chart scalar curvature computed from the coordinate metric. -/
noncomputable def ChartSpacetime.scalarCurvature (X : ChartSpacetime)
    (x : SpacetimeChart) : ℝ :=
  X.metric.ricciScalar x

/-- Chart Einstein tensor computed from the coordinate metric. -/
noncomputable def ChartSpacetime.einstein (X : ChartSpacetime)
    (x : SpacetimeChart) (i j : Fin 1 ⊕ Fin 3) : ℝ :=
  X.metric.einsteinComp x i j

private lemma minkowski_gComp_eq (x : SpacetimeChart) (μ ν : Fin 1 ⊕ Fin 3) :
    (CoordinateMetric.minkowski 3).gComp x μ ν = minkowskiMatrix μ ν := by
  simp [CoordinateMetric.gComp, CoordinateMetric.minkowski, CoordinateMetric.const,
    CoordinateMetric.ofInvLeft, realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]

private lemma minkowski_ginvComp_eq (x : SpacetimeChart) (μ ν : Fin 1 ⊕ Fin 3) :
    (CoordinateMetric.minkowski 3).ginvComp x μ ν = minkowskiMatrix μ ν := by
  simp [CoordinateMetric.ginvComp, CoordinateMetric.minkowski, CoordinateMetric.const,
    CoordinateMetric.ofInvLeft, realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix]

lemma minkowskiChart_christoffel_zero (x : SpacetimeChart) (k i j : Fin 1 ⊕ Fin 3) :
    minkowskiChart.christoffel x k i j = 0 := by
  change (CoordinateMetric.minkowski 3).christoffel x k i j = 0
  exact CoordinateMetric.christoffel_const (CoordinateMetric.minkowski 3) x
    (Filter.Eventually.of_forall fun y => CoordinateMetric.minkowski_g_eq x y) k i j

lemma minkowskiChart_riemann_zero (x : SpacetimeChart)
    (ρ σ μ ν : Fin 1 ⊕ Fin 3) :
    minkowskiChart.riemann x ρ σ μ ν = 0 := by
  simp only [ChartSpacetime.riemann, minkowskiChart]
  exact CoordinateMetric.riemannComp_const (CoordinateMetric.minkowski 3) x
    (Filter.Eventually.of_forall fun y => CoordinateMetric.minkowski_g_eq x y) ρ σ μ ν

lemma minkowskiChart_ricci_zero (x : SpacetimeChart) (σ ν : Fin 1 ⊕ Fin 3) :
    minkowskiChart.ricci x σ ν = 0 := by
  simp only [ChartSpacetime.ricci, minkowskiChart]
  exact CoordinateMetric.ricciComp_const (CoordinateMetric.minkowski 3) x
    (Filter.Eventually.of_forall fun y => CoordinateMetric.minkowski_g_eq x y) σ ν

lemma minkowskiChart_scalar_zero (x : SpacetimeChart) :
    minkowskiChart.scalarCurvature x = 0 := by
  simp only [ChartSpacetime.scalarCurvature, minkowskiChart]
  exact CoordinateMetric.ricciScalar_const (CoordinateMetric.minkowski 3) x
    (Filter.Eventually.of_forall fun y => CoordinateMetric.minkowski_g_eq x y)

lemma minkowskiChart_einstein_zero (x : SpacetimeChart) (i j : Fin 1 ⊕ Fin 3) :
    minkowskiChart.einstein x i j = 0 := by
  simp only [ChartSpacetime.einstein, minkowskiChart]
  exact CoordinateMetric.einsteinComp_const (CoordinateMetric.minkowski 3) x
    (Filter.Eventually.of_forall fun y => CoordinateMetric.minkowski_g_eq x y) i j

/-! ## D. Chart causal classification -/

/-- The squared Lorentzian norm of a chart tangent vector. -/
noncomputable def ChartSpacetime.normSq (X : ChartSpacetime)
    (x : SpacetimeChart) (v : SpacetimeChart) : ℝ :=
  ∑ i : Fin 1 ⊕ Fin 3, ∑ j : Fin 1 ⊕ Fin 3,
    X.coordinateMetric x i j * v i * v j

/-- A chart vector is timelike when its squared Lorentzian norm is positive
in the current mostly-minus coordinate metric convention. -/
def ChartSpacetime.IsTimelike (X : ChartSpacetime)
    (x : SpacetimeChart) (v : SpacetimeChart) : Prop :=
  0 < X.normSq x v

/-- A chart vector is null when its squared Lorentzian norm vanishes. -/
def ChartSpacetime.IsNull (X : ChartSpacetime)
    (x : SpacetimeChart) (v : SpacetimeChart) : Prop :=
  X.normSq x v = 0

/-- A chart vector is spacelike when its squared Lorentzian norm is negative
in the current mostly-minus coordinate metric convention. -/
def ChartSpacetime.IsSpacelike (X : ChartSpacetime)
    (x : SpacetimeChart) (v : SpacetimeChart) : Prop :=
  X.normSq x v < 0

private lemma minkowskiChart_normSq_components (x : SpacetimeChart) (v : SpacetimeChart) :
    minkowskiChart.normSq x v =
      (v (Sum.inl 0)) ^ 2 - (v (Sum.inr 0)) ^ 2 -
        (v (Sum.inr 1)) ^ 2 - (v (Sum.inr 2)) ^ 2 := by
  simp [ChartSpacetime.normSq, ChartSpacetime.coordinateMetric, minkowskiChart,
    minkowski_gComp_eq, Fintype.sum_sum_type, Fin.sum_univ_three,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i,
    minkowskiMatrix.off_diag_zero]
  ring

lemma minkowskiChart_normSq (x : SpacetimeChart) (v : SpacetimeChart) :
    minkowskiChart.normSq x v =
      (v (Sum.inl 0)) ^ 2 - (v (Sum.inr 0)) ^ 2 -
        (v (Sum.inr 1)) ^ 2 - (v (Sum.inr 2)) ^ 2 :=
  minkowskiChart_normSq_components x v

/-- The time basis vector is timelike in the Minkowski chart. -/
lemma minkowskiChart_timelike_time (x : SpacetimeChart) :
    minkowskiChart.IsTimelike x (Lorentz.Vector.basis (Sum.inl 0)) := by
  rw [ChartSpacetime.IsTimelike, minkowskiChart_normSq]
  norm_num [Lorentz.Vector.basis_apply]

/-- A spatial basis vector is spacelike in the Minkowski chart. -/
lemma minkowskiChart_spacelike_space (x : SpacetimeChart) :
    minkowskiChart.IsSpacelike x (Lorentz.Vector.basis (Sum.inr 0)) := by
  rw [ChartSpacetime.IsSpacelike, minkowskiChart_normSq]
  norm_num [Lorentz.Vector.basis_apply]

/-- The lightlike vector `(1, 1, 0, 0)` in the chart slot ordering. -/
def lightlikeVector : SpacetimeChart :=
  ⟨fun i => match i with
    | Sum.inl _ => 1
    | Sum.inr j => if j = 0 then 1 else 0⟩

/-- `(1, 1, 0, 0)` is null in the Minkowski chart. -/
lemma minkowskiChart_null_lightlike (x : SpacetimeChart) :
    minkowskiChart.IsNull x lightlikeVector := by
  rw [ChartSpacetime.IsNull, minkowskiChart_normSq]
  norm_num [lightlikeVector]

/-- The three causal characters of a Lorentzian tangent vector. -/
inductive CausalCharacter
  | timelike
  | null
  | spacelike
  deriving DecidableEq, Repr

/-- The causal character of a chart tangent vector. -/
noncomputable def ChartSpacetime.causalCharacter (X : ChartSpacetime)
    (x : SpacetimeChart) (v : SpacetimeChart) : CausalCharacter := by
  classical
  exact if X.IsTimelike x v then .timelike
    else if X.IsNull x v then .null
    else .spacelike

lemma ChartSpacetime.causalCharacter_eq_timelike_of_pos
    (X : ChartSpacetime) (x : SpacetimeChart) (v : SpacetimeChart)
    (h : X.IsTimelike x v) :
    X.causalCharacter x v = .timelike := by
  simp [ChartSpacetime.causalCharacter, h]

lemma ChartSpacetime.causalCharacter_eq_null_of_eq
    (X : ChartSpacetime) (x : SpacetimeChart) (v : SpacetimeChart)
    (h : X.IsNull x v) :
    X.causalCharacter x v = .null := by
  have ht : ¬ X.IsTimelike x v := by
    intro ht
    rw [ChartSpacetime.IsTimelike] at ht
    rw [ChartSpacetime.IsNull] at h
    linarith
  simp [ChartSpacetime.causalCharacter, ht, h]

lemma ChartSpacetime.causalCharacter_eq_spacelike_of_neg
    (X : ChartSpacetime) (x : SpacetimeChart) (v : SpacetimeChart)
    (h : X.IsSpacelike x v) :
    X.causalCharacter x v = .spacelike := by
  have ht : ¬ X.IsTimelike x v := by
    intro ht
    rw [ChartSpacetime.IsTimelike] at ht
    rw [ChartSpacetime.IsSpacelike] at h
    linarith
  have hn : ¬ X.IsNull x v := by
    intro hn
    rw [ChartSpacetime.IsNull] at hn
    rw [ChartSpacetime.IsSpacelike] at h
    linarith
  simp [ChartSpacetime.causalCharacter, ht, hn]

/-! ## E. Covariant derivatives and the Levi-Civita property -/

/-- The coordinate covariant derivative of a vector field,
`∇_i v^k = ∂_i v^k + Γ^k_{ij} v^j`. -/
noncomputable def ChartSpacetime.covariantDerivVector
    (X : ChartSpacetime) (v : SpacetimeChart → SpacetimeChart)
    (x : SpacetimeChart) (i k : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ i (fun y => v y k) x +
    ∑ j : Fin 1 ⊕ Fin 3, X.christoffel x k i j * v x j

/-- A constant vector field has vanishing coordinate covariant derivative in the
Minkowski chart. -/
lemma minkowskiChart_covariantDerivVector_const
    (v : SpacetimeChart) (x : SpacetimeChart) (i k : Fin 1 ⊕ Fin 3) :
    minkowskiChart.covariantDerivVector (fun _ => v) x i k = 0 := by
  simp [ChartSpacetime.covariantDerivVector, minkowskiChart_christoffel_zero,
    SpaceTime.deriv_const_at]

/-- The chart Christoffel symbols are torsion-free: `Γ^k_{ij} = Γ^k_{ji}`. -/
lemma ChartSpacetime.christoffel_symm (X : ChartSpacetime)
    (x : SpacetimeChart) (k i j : Fin 1 ⊕ Fin 3) :
    X.christoffel x k i j = X.christoffel x k j i :=
  X.metric.christoffel_symm x k i j

/-- The coordinate covariant derivative of the metric,
`∇_i g_{jk} = ∂_i g_{jk} - Γ^l_{ij} g_{lk} - Γ^l_{ik} g_{jl}`. -/
noncomputable def ChartSpacetime.metricCovariantDeriv
    (X : ChartSpacetime) (x : SpacetimeChart) (i j k : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ i (fun y => X.coordinateMetric y j k) x
    - ∑ l : Fin 1 ⊕ Fin 3, X.christoffel x l i j * X.coordinateMetric x l k
    - ∑ l : Fin 1 ⊕ Fin 3, X.christoffel x l i k * X.coordinateMetric x j l

/-- The Minkowski chart is metric compatible: the covariant derivative of the
metric vanishes. -/
lemma minkowskiChart_metricCovariantDeriv_zero
    (x : SpacetimeChart) (i j k : Fin 1 ⊕ Fin 3) :
    minkowskiChart.metricCovariantDeriv x i j k = 0 := by
  have hx : x ∈ minkowskiChart.metric.domain := by
    rw [minkowskiChart.metric_domain]
    exact Set.mem_univ x
  have h := (CoordinateMetric.minkowski 3).metric_compatibility hx i j k
  simp only [ChartSpacetime.metricCovariantDeriv, ChartSpacetime.christoffel,
    ChartSpacetime.coordinateMetric, minkowskiChart]
  rw [h]
  ring

/-- **General chart-level metric compatibility**: every `ChartSpacetime` has
vanishing coordinate covariant derivative of the metric, `∇_i g_{jk} = 0`. -/
lemma ChartSpacetime.metricCovariantDeriv_eq_zero (X : ChartSpacetime)
    (x : SpacetimeChart) (i j k : Fin 1 ⊕ Fin 3) :
    X.metricCovariantDeriv x i j k = 0 := by
  have hx : x ∈ X.metric.domain := by
    rw [X.metric_domain]
    exact Set.mem_univ x
  have h := X.metric.metric_compatibility hx i j k
  simp only [ChartSpacetime.metricCovariantDeriv, ChartSpacetime.christoffel,
    ChartSpacetime.coordinateMetric]
  rw [h]
  ring

/-- A chart-level Levi-Civita certificate: torsion-freeness together with metric
compatibility. -/
structure ChartSpacetime.IsLeviCivita (X : ChartSpacetime) : Prop where
  /-- The coordinate connection is torsion-free. -/
  torsion_free : ∀ (x : SpacetimeChart) (k i j : Fin 1 ⊕ Fin 3),
    X.christoffel x k i j = X.christoffel x k j i
  /-- The coordinate covariant derivative of the metric vanishes. -/
  metric_compatible : ∀ (x : SpacetimeChart) (i j k : Fin 1 ⊕ Fin 3),
    X.metricCovariantDeriv x i j k = 0

/-- Every `ChartSpacetime` carries a canonical torsion-free, metric-compatible
Levi-Civita connection in its coordinate chart. -/
lemma ChartSpacetime.isLeviCivita (X : ChartSpacetime) : X.IsLeviCivita where
  torsion_free := X.christoffel_symm
  metric_compatible := X.metricCovariantDeriv_eq_zero

/-- The Minkowski chart carries a chart-level Levi-Civita connection. -/
lemma minkowskiChart_isLeviCivita : minkowskiChart.IsLeviCivita :=
  minkowskiChart.isLeviCivita

/-- Every chart tangent vector has one of the three causal characters. -/
lemma ChartSpacetime.causalCharacter_cases (X : ChartSpacetime)
    (x : SpacetimeChart) (v : SpacetimeChart) :
    X.causalCharacter x v = .timelike ∨
      X.causalCharacter x v = .null ∨
      X.causalCharacter x v = .spacelike := by
  cases X.causalCharacter x v <;> simp

/-! ## F. Mathlib charted-manifold bridge and global hyperbolicity -/

/-- A `ChartSpacetime` whose chart bijection is a Mathlib homeomorphism,
equipping its carrier with a `ChartedSpace SpacetimeChart` manifold atlas. -/
structure SmoothChartSpacetime extends ChartSpacetime where
  /-- Global chart homeomorphism onto the chart coordinate model. -/
  chartHomeo : @Homeomorph carrier SpacetimeChart topology inferInstance
  /-- Compatibility with `ChartSpacetime.chart`. -/
  chart_eq : ∀ p, chart p = chartHomeo p

/-- Construct a Mathlib `ChartedSpace SpacetimeChart` structure on any
`SmoothChartSpacetime` carrier. -/
@[instance_reducible]
noncomputable def SmoothChartSpacetime.chartedSpace (X : SmoothChartSpacetime) :
    @ChartedSpace SpacetimeChart _ X.carrier X.topology :=
  let _ : TopologicalSpace X.carrier := X.topology
  X.chartHomeo.symm.chartedSpace

/-- Minkowski spacetime as a `SmoothChartSpacetime`. -/
noncomputable def minkowskiSmoothChart : SmoothChartSpacetime where
  toChartSpacetime := minkowskiChart
  chartHomeo := Homeomorph.refl SpacetimeChart
  chart_eq := fun _ => rfl

/-- A `C¹` future-directed timelike curve in a chart spacetime. -/
def ChartSpacetime.IsFutureTimelikeCurve (X : ChartSpacetime)
    (γ : ℝ → SpacetimeChart) : Prop :=
  (∀ t, DifferentiableAt ℝ γ t) ∧
  (∀ t, X.IsTimelike (γ t) (deriv γ t)) ∧
  (∀ t, 0 < deriv γ t (Sum.inl 0))

/-- A `C¹` future-directed causal curve in a chart spacetime. -/
def ChartSpacetime.IsFutureCausalCurve (X : ChartSpacetime)
    (γ : ℝ → SpacetimeChart) : Prop :=
  (∀ t, DifferentiableAt ℝ γ t) ∧
  (∀ t, X.IsTimelike (γ t) (deriv γ t) ∨ X.IsNull (γ t) (deriv γ t)) ∧
  (∀ t, 0 ≤ deriv γ t (Sum.inl 0))

/-- Causal precedence `p ≤ q` via a future-directed causal curve on `[0, 1]`. -/
def ChartSpacetime.CausalPrecedes (X : ChartSpacetime)
    (p q : SpacetimeChart) : Prop :=
  ∃ γ : ℝ → SpacetimeChart, X.IsFutureCausalCurve γ ∧ γ 0 = p ∧ γ 1 = q

/-- A set `S` is a chart Cauchy surface when every inextendible future-directed
timelike curve (with unbounded coordinate time) meets `S` at a unique parameter
value. -/
def ChartSpacetime.IsCauchySurface (X : ChartSpacetime)
    (S : Set SpacetimeChart) : Prop :=
  ∀ γ : ℝ → SpacetimeChart,
    X.IsFutureTimelikeCurve γ →
    Function.Surjective (fun t => γ t (Sum.inl 0)) →
    ∃! t : ℝ, γ t ∈ S

/-- A chart spacetime is globally hyperbolic when it admits a Cauchy surface. -/
def ChartSpacetime.IsGloballyHyperbolic (X : ChartSpacetime) : Prop :=
  ∃ S : Set SpacetimeChart, X.IsCauchySurface S

/-- Coordinate time along a future-directed timelike curve has positive
time derivative. -/
lemma hasDerivAt_coord_zero_pos {γ : ℝ → SpacetimeChart}
    (hdiff : ∀ t, DifferentiableAt ℝ γ t) (hpos : ∀ t, 0 < deriv γ t (Sum.inl 0))
    (t : ℝ) :
    0 < deriv (fun s => γ s (Sum.inl 0)) t := by
  have hCLM : HasFDerivAt (fun v : SpacetimeChart => v (Sum.inl 0))
      (Lorentz.Vector.coordCLM (Sum.inl 0)) (γ t) :=
    (Lorentz.Vector.coordCLM (Sum.inl 0)).hasFDerivAt
  have hcomp := hCLM.comp_hasDerivAt t (hdiff t).hasDerivAt
  have hcomp' : HasDerivAt (fun s => γ s (Sum.inl 0))
      (deriv γ t (Sum.inl 0)) t := by
    simpa [Function.comp_def, Lorentz.Vector.coordCLM_apply] using hcomp
  simpa [hcomp'.deriv] using hpos t

/-- The constant-time slice `t = 0` is a Cauchy surface in `minkowskiChart`. -/
lemma minkowskiChart_t0_cauchySurface :
    minkowskiChart.IsCauchySurface {x : SpacetimeChart | x (Sum.inl 0) = 0} := by
  intro γ ⟨hdiff, _htime, hpos⟩ hsurj
  obtain ⟨t₀, ht₀⟩ := hsurj 0
  have hmono : StrictMono (fun t => γ t (Sum.inl 0)) :=
    strictMono_of_deriv_pos (hasDerivAt_coord_zero_pos hdiff hpos)
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht
  exact hmono.injective (by simpa [Set.mem_ofPred_eq, ht₀] using ht)

/-- Minkowski spacetime is globally hyperbolic. -/
lemma minkowskiChart_globallyHyperbolic :
    minkowskiChart.IsGloballyHyperbolic :=
  ⟨{x : SpacetimeChart | x (Sum.inl 0) = 0}, minkowskiChart_t0_cauchySurface⟩

/-! ## G. Chart-level isometries and embeddings

These structures supply the isometry/embedding API needed by the maximal-
development layer at chart scope.  They preserve the chart coordinate and the
metric and inverse-metric components; they do not assert that a chart embeds
into a geometric 4D Lorentzian manifold.
-/

/-- A chart-level isometry between two chart spacetimes: an equivalence of
carriers that commutes with the charts and preserves the coordinate metric
components and their inverse components. -/
structure ChartSpacetime.Isometry (X Y : ChartSpacetime) where
  /-- The underlying equivalence of carriers. -/
  toEquiv : X.carrier ≃ Y.carrier
  /-- The equivalence is compatible with the chosen charts. -/
  chart_comm : ∀ p : X.carrier, Y.chart (toEquiv p) = X.chart p
  /-- The covariant metric components are preserved. -/
  metric_pullback : ∀ x (i j : Fin 1 ⊕ Fin 3),
    Y.coordinateMetric x i j = X.coordinateMetric x i j
  /-- The inverse metric components are preserved. -/
  inverse_pullback : ∀ x (i j : Fin 1 ⊕ Fin 3),
    Y.coordinateInverseMetric x i j = X.coordinateInverseMetric x i j

namespace ChartSpacetime.Isometry

/-- The identity chart isometry. -/
def refl (X : ChartSpacetime) : ChartSpacetime.Isometry X X where
  toEquiv := Equiv.refl X.carrier
  chart_comm := fun _ => rfl
  metric_pullback := fun _ _ _ => rfl
  inverse_pullback := fun _ _ _ => rfl

/-- The inverse of a chart isometry. -/
def symm {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y) :
    ChartSpacetime.Isometry Y X where
  toEquiv := e.toEquiv.symm
  chart_comm := by
    intro p
    have h := e.chart_comm (e.toEquiv.symm p)
    simpa using h.symm
  metric_pullback := by
    intro x i j
    exact (e.metric_pullback x i j).symm
  inverse_pullback := by
    intro x i j
    exact (e.inverse_pullback x i j).symm

/-- An isometry preserves the covariant coordinate metric. -/
lemma coordinateMetric_eq {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (x : SpacetimeChart) : Y.coordinateMetric x = X.coordinateMetric x := by
  funext i j
  exact e.metric_pullback x i j

/-- An isometry preserves the inverse coordinate metric. -/
lemma coordinateInverseMetric_eq {X Y : ChartSpacetime}
    (e : ChartSpacetime.Isometry X Y) (x : SpacetimeChart) :
    Y.coordinateInverseMetric x = X.coordinateInverseMetric x := by
  funext i j
  exact e.inverse_pullback x i j

/-- An isometry preserves the squared Lorentzian norm of every vector. -/
lemma normSq_eq {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (x : SpacetimeChart) (v : SpacetimeChart) : Y.normSq x v = X.normSq x v := by
  simp only [ChartSpacetime.normSq, e.coordinateMetric_eq x]

/-- An isometry preserves timelikeness. -/
lemma isTimelike_iff {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (x : SpacetimeChart) (v : SpacetimeChart) :
    Y.IsTimelike x v ↔ X.IsTimelike x v := by
  simp only [ChartSpacetime.IsTimelike, e.normSq_eq x v]

/-- An isometry preserves nullness. -/
lemma isNull_iff {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (x : SpacetimeChart) (v : SpacetimeChart) :
    Y.IsNull x v ↔ X.IsNull x v := by
  simp only [ChartSpacetime.IsNull, e.normSq_eq x v]

/-- An isometry preserves spacelikeness. -/
lemma isSpacelike_iff {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (x : SpacetimeChart) (v : SpacetimeChart) :
    Y.IsSpacelike x v ↔ X.IsSpacelike x v := by
  simp only [ChartSpacetime.IsSpacelike, e.normSq_eq x v]

/-- An isometry preserves future-directed timelike curves. -/
lemma isFutureTimelikeCurve_iff {X Y : ChartSpacetime}
    (e : ChartSpacetime.Isometry X Y) (γ : ℝ → SpacetimeChart) :
    Y.IsFutureTimelikeCurve γ ↔ X.IsFutureTimelikeCurve γ := by
  simp only [ChartSpacetime.IsFutureTimelikeCurve, e.isTimelike_iff]

/-- An isometry preserves future-directed causal curves. -/
lemma isFutureCausalCurve_iff {X Y : ChartSpacetime}
    (e : ChartSpacetime.Isometry X Y) (γ : ℝ → SpacetimeChart) :
    Y.IsFutureCausalCurve γ ↔ X.IsFutureCausalCurve γ := by
  simp only [ChartSpacetime.IsFutureCausalCurve, e.isTimelike_iff, e.isNull_iff]

/-- An isometry preserves causal precedence. -/
lemma causalPrecedes_iff {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (p q : SpacetimeChart) : Y.CausalPrecedes p q ↔ X.CausalPrecedes p q := by
  simp only [ChartSpacetime.CausalPrecedes, e.isFutureCausalCurve_iff]

/-- An isometry preserves Cauchy surfaces. -/
lemma isCauchySurface_iff {X Y : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (S : Set SpacetimeChart) : Y.IsCauchySurface S ↔ X.IsCauchySurface S := by
  simp only [ChartSpacetime.IsCauchySurface, e.isFutureTimelikeCurve_iff]

/-- Global hyperbolicity is an isometry invariant of chart spacetimes. -/
lemma isGloballyHyperbolic_iff {X Y : ChartSpacetime}
    (e : ChartSpacetime.Isometry X Y) :
    Y.IsGloballyHyperbolic ↔ X.IsGloballyHyperbolic := by
  simp only [ChartSpacetime.IsGloballyHyperbolic, e.isCauchySurface_iff]

/-- Composition of chart isometries. -/
def trans {X Y Z : ChartSpacetime} (e : ChartSpacetime.Isometry X Y)
    (f : ChartSpacetime.Isometry Y Z) : ChartSpacetime.Isometry X Z where
  toEquiv := e.toEquiv.trans f.toEquiv
  chart_comm := by
    intro p
    simp [Equiv.trans_apply, f.chart_comm, e.chart_comm]
  metric_pullback := by
    intro x i j
    rw [f.metric_pullback x i j, e.metric_pullback x i j]
  inverse_pullback := by
    intro x i j
    rw [f.inverse_pullback x i j, e.inverse_pullback x i j]

end ChartSpacetime.Isometry

/-- Existence of a chart isometry. -/
def ChartSpacetime.IsIsometric (X Y : ChartSpacetime) : Prop :=
  Nonempty (ChartSpacetime.Isometry X Y)

/-- Chart isometry is reflexive. -/
lemma ChartSpacetime.isometric_refl (X : ChartSpacetime) :
    ChartSpacetime.IsIsometric X X :=
  ⟨ChartSpacetime.Isometry.refl X⟩

/-- Chart isometry is symmetric. -/
lemma ChartSpacetime.isometric_symm {X Y : ChartSpacetime}
    (h : ChartSpacetime.IsIsometric X Y) : ChartSpacetime.IsIsometric Y X :=
  h.elim fun e => ⟨e.symm⟩

/-- Chart isometry is transitive. -/
lemma ChartSpacetime.isometric_trans {X Y Z : ChartSpacetime}
    (hXY : ChartSpacetime.IsIsometric X Y) (hYZ : ChartSpacetime.IsIsometric Y Z) :
    ChartSpacetime.IsIsometric X Z :=
  hXY.elim fun e => hYZ.elim fun f => ⟨e.trans f⟩

/-- A chart-level embedding: an injective map that commutes with the charts
and preserves the coordinate metric and inverse-metric components. -/
structure ChartSpacetime.Embedding (X Y : ChartSpacetime) where
  /-- The underlying map of carriers. -/
  toFun : X.carrier → Y.carrier
  /-- The map is injective. -/
  injective : Function.Injective toFun
  /-- The embedding is compatible with the chosen charts. -/
  chart_comm : ∀ p : X.carrier, Y.chart (toFun p) = X.chart p
  /-- The covariant metric components are preserved. -/
  metric_pullback : ∀ x (i j : Fin 1 ⊕ Fin 3),
    Y.coordinateMetric x i j = X.coordinateMetric x i j
  /-- The inverse metric components are preserved. -/
  inverse_pullback : ∀ x (i j : Fin 1 ⊕ Fin 3),
    Y.coordinateInverseMetric x i j = X.coordinateInverseMetric x i j

namespace ChartSpacetime.Embedding

/-- The identity embedding. -/
def refl (X : ChartSpacetime) : ChartSpacetime.Embedding X X where
  toFun := id
  injective := Function.injective_id
  chart_comm := fun _ => rfl
  metric_pullback := fun _ _ _ => rfl
  inverse_pullback := fun _ _ _ => rfl

/-- Composition of chart embeddings. -/
def trans {X Y Z : ChartSpacetime} (e : ChartSpacetime.Embedding X Y)
    (f : ChartSpacetime.Embedding Y Z) : ChartSpacetime.Embedding X Z where
  toFun := f.toFun ∘ e.toFun
  injective := f.injective.comp e.injective
  chart_comm := by
    intro p
    simp [Function.comp_apply, f.chart_comm, e.chart_comm]
  metric_pullback := by
    intro x i j
    rw [f.metric_pullback x i j, e.metric_pullback x i j]
  inverse_pullback := by
    intro x i j
    rw [f.inverse_pullback x i j, e.inverse_pullback x i j]

end ChartSpacetime.Embedding

end GeneralRelativity
