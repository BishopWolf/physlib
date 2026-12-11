/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.KretschmannReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Value of the Kretschmann scalar of the static toroidal metric

The Kretschmann scalar of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²D⁻² dη² + a² sinh²ξ D⁻² dφ²`, with
`D = cosh ξ - cos η`, in terms of the profile and its first two derivatives.

## i. Overview

`ToroidalMetric.kretschmann_eq` writes the scalar as a sum over the four covariant indices of a
diagonal weight times the square of a covariant Riemann component. The covariant components of the
chart are the six values of `Toroidal/KretschmannReduction.lean` together with `R_{ξφηφ}`, and the
fourteen patterns of that file are the only ones that vanish; every other index quadruple repeats
an index inside a pair.

Section A records the neighbourhood facts the algebraic symmetries of the curvature need, and the
two lemmas stating that a repeated index inside a pair annihilates a component. Section B rewrites
each surviving orientation of the seven nonvanishing components into the orientation in which its
value is stated: the symmetries of the curvature only change the sign, so the squares agree.
Section C collapses the sum: each of the six components whose index pairs agree survives in four
orientations and `R_{ξφηφ}`, whose index pairs are distinct, in eight, which gives the scalar as a
sum of seven weighted squares. Section D substitutes the seven values.

## ii. Key results

- `ToroidalMetric.regular_mem_nhds` : the regular chart is a neighbourhood of each of its points.
- `ToroidalMetric.kretschmann_eq_seven` : the Kretschmann scalar as a sum of the seven nonvanishing
  components squared, weighted by the inverse metric.
- `ToroidalMetric.kretschmann_value` : the same sum with the seven component values substituted.

## iii. Table of contents

- A. The regular chart and repeated indices
- B. Orientations of the covariant components
- C. The scalar as a sum of weighted squares
- D. The value of the Kretschmann scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13 (Sec. 13.5).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The regular chart and repeated indices

The algebraic symmetries of `CoordinateMetric.covariantRiemannComp` ask for a `C²` metric on a
neighbourhood of the point, and the toroidal chart is regular on `S.regular`.

-/

/-- The angular scale of the chart depends continuously on the point. -/
private lemma continuousAt_scale (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular) :
    ContinuousAt (fun y : SpaceTime 3 => S.scale y) x := by
  have hD : ContinuousAt (fun y : SpaceTime 3 => S.conformal y) x :=
    (contDiffAt_two_conformal S x).continuousAt
  have hne : S.conformal x ≠ 0 := conformal_ne_zero S hx
  simp only [scale]
  exact ContinuousAt.div continuousAt_const (hD.pow 2) (pow_ne_zero 2 hne)

/-- The axial scale of the chart depends continuously on the point. -/
private lemma continuousAt_axialScale (S : ToroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) : ContinuousAt (fun y : SpaceTime 3 => S.axialScale y) x := by
  have hD : ContinuousAt (fun y : SpaceTime 3 => S.conformal y) x :=
    (contDiffAt_two_conformal S x).continuousAt
  have hsinh : ContinuousAt (fun y : SpaceTime 3 => Real.sinh (radialCoord y)) x :=
    Real.continuous_sinh.continuousAt.comp (contDiffAt_two_radialCoord x).continuousAt
  have hne : S.conformal x ≠ 0 := conformal_ne_zero S hx
  simp only [axialScale]
  exact ContinuousAt.div (continuousAt_const.mul (hsinh.pow 2)) (hD.pow 2) (pow_ne_zero 2 hne)

/-- The regular chart of the metric is a neighbourhood of each of its points. -/
lemma regular_mem_nhds (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) : S.regular ∈ nhds x := by
  have hf : ContinuousAt (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    ContinuousAt.comp hcont (contDiffAt_two_radialCoord x).continuousAt
  show ∀ᶠ y in nhds x, y ∈ S.regular
  exact (hf.eventually_ne hx.1).and
    ((continuousAt_scale S x hx).eventually_ne hx.2.1 |>.and
      ((continuousAt_axialScale S x hx).eventually_ne hx.2.2))

/-- A covariant component whose first pair repeats an index vanishes. -/
private lemma self_first (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x)
    (ρ μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.covariantRiemannComp x ρ ρ μ ν = 0 := by
  have h := S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 ρ ρ μ ν
  linarith

/-- A covariant component whose second pair repeats an index vanishes. -/
private lemma self_last (S : ToroidalMetric) (x : SpaceTime 3) (ρ σ μ : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.covariantRiemannComp x ρ σ μ μ = 0 := by
  have h := S.toCoordinateMetric.covariantRiemannComp_skew_last x ρ σ μ μ
  linarith

/-!

## B. Orientations of the covariant components

Swapping the indices of a pair, or exchanging the two pairs, only changes the sign of a component,
so its square is the same in every orientation. Each lemma below carries one orientation of one of
the twenty-one index patterns to the orientation in which `Toroidal/KretschmannReduction.lean`
states its value.

-/

/-- The orientation `trrt` of the covariant component. -/
private lemma sq_trrt (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inl 0)]
  ring

/-- The orientation `trht` of the covariant component. -/
private lemma sq_trht (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inl 0)]
  ring

/-- The orientation `trhr` of the covariant component. -/
private lemma sq_trhr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `trpt` of the covariant component. -/
private lemma sq_trpt (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inl 0)]
  ring

/-- The orientation `trpr` of the covariant component. -/
private lemma sq_trpr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `trph` of the covariant component. -/
private lemma sq_trph (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `thtr` of the covariant component. -/
private lemma sq_thtr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]

/-- The orientation `thrt` of the covariant component. -/
private lemma sq_thrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `thht` of the covariant component. -/
private lemma sq_thht (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0)]
  ring

/-- The orientation `thhr` of the covariant component. -/
private lemma sq_thhr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `thpt` of the covariant component. -/
private lemma sq_thpt (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0)]
  ring

/-- The orientation `thpr` of the covariant component. -/
private lemma sq_thpr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `thph` of the covariant component. -/
private lemma sq_thph (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `tptr` of the covariant component. -/
private lemma sq_tptr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]

/-- The orientation `tpth` of the covariant component. -/
private lemma sq_tpth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]

/-- The orientation `tprt` of the covariant component. -/
private lemma sq_tprt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `tpht` of the covariant component. -/
private lemma sq_tpht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `tphr` of the covariant component. -/
private lemma sq_tphr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `tppt` of the covariant component. -/
private lemma sq_tppt (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0)]
  ring

/-- The orientation `tppr` of the covariant component. -/
private lemma sq_tppr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `tpph` of the covariant component. -/
private lemma sq_tpph (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `rttr` of the covariant component. -/
private lemma sq_rttr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `rtth` of the covariant component. -/
private lemma sq_rtth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `rttp` of the covariant component. -/
private lemma sq_rttp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `rtrt` of the covariant component. -/
private lemma sq_rtrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inl 0)]
  ring

/-- The orientation `rtrh` of the covariant component. -/
private lemma sq_rtrh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `rtrp` of the covariant component. -/
private lemma sq_rtrp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `rtht` of the covariant component. -/
private lemma sq_rtht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inl 0)]
  ring

/-- The orientation `rthr` of the covariant component. -/
private lemma sq_rthr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `rthp` of the covariant component. -/
private lemma sq_rthp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 2)]
  ring

/-- The orientation `rtpt` of the covariant component. -/
private lemma sq_rtpt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inl 0)]
  ring

/-- The orientation `rtpr` of the covariant component. -/
private lemma sq_rtpr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `rtph` of the covariant component. -/
private lemma sq_rtph (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `rhtr` of the covariant component. -/
private lemma sq_rhtr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]

/-- The orientation `rhth` of the covariant component. -/
private lemma sq_rhth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1)]

/-- The orientation `rhtp` of the covariant component. -/
private lemma sq_rhtp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2)]

/-- The orientation `rhrt` of the covariant component. -/
private lemma sq_rhrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `rhht` of the covariant component. -/
private lemma sq_rhht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `rhhr` of the covariant component. -/
private lemma sq_rhhr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `rhpt` of the covariant component. -/
private lemma sq_rhpt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `rhpr` of the covariant component. -/
private lemma sq_rhpr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `rhph` of the covariant component. -/
private lemma sq_rhph (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `rptr` of the covariant component. -/
private lemma sq_rptr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]

/-- The orientation `rpth` of the covariant component. -/
private lemma sq_rpth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]

/-- The orientation `rptp` of the covariant component. -/
private lemma sq_rptp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]

/-- The orientation `rprt` of the covariant component. -/
private lemma sq_rprt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `rprh` of the covariant component. -/
private lemma sq_rprh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]

/-- The orientation `rpht` of the covariant component. -/
private lemma sq_rpht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `rphr` of the covariant component. -/
private lemma sq_rphr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `rppt` of the covariant component. -/
private lemma sq_rppt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `rppr` of the covariant component. -/
private lemma sq_rppr (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `rpph` of the covariant component. -/
private lemma sq_rpph (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `httr` of the covariant component. -/
private lemma sq_httr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `htth` of the covariant component. -/
private lemma sq_htth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `http` of the covariant component. -/
private lemma sq_http (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `htrt` of the covariant component. -/
private lemma sq_htrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `htrh` of the covariant component. -/
private lemma sq_htrh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `htrp` of the covariant component. -/
private lemma sq_htrp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `htht` of the covariant component. -/
private lemma sq_htht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0)]
  ring

/-- The orientation `hthr` of the covariant component. -/
private lemma sq_hthr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `hthp` of the covariant component. -/
private lemma sq_hthp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 2)]
  ring

/-- The orientation `htpt` of the covariant component. -/
private lemma sq_htpt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0)]
  ring

/-- The orientation `htpr` of the covariant component. -/
private lemma sq_htpr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `htph` of the covariant component. -/
private lemma sq_htph (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `hrtr` of the covariant component. -/
private lemma sq_hrtr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `hrth` of the covariant component. -/
private lemma sq_hrth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `hrtp` of the covariant component. -/
private lemma sq_hrtp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `hrrt` of the covariant component. -/
private lemma sq_hrrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `hrrh` of the covariant component. -/
private lemma sq_hrrh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `hrrp` of the covariant component. -/
private lemma sq_hrrp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `hrht` of the covariant component. -/
private lemma sq_hrht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `hrhr` of the covariant component. -/
private lemma sq_hrhr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `hrhp` of the covariant component. -/
private lemma sq_hrhp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2)]
  ring

/-- The orientation `hrpt` of the covariant component. -/
private lemma sq_hrpt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `hrpr` of the covariant component. -/
private lemma sq_hrpr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `hrph` of the covariant component. -/
private lemma sq_hrph (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `hptr` of the covariant component. -/
private lemma sq_hptr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]

/-- The orientation `hpth` of the covariant component. -/
private lemma sq_hpth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]

/-- The orientation `hptp` of the covariant component. -/
private lemma sq_hptp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]

/-- The orientation `hprt` of the covariant component. -/
private lemma sq_hprt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `hprh` of the covariant component. -/
private lemma sq_hprh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]

/-- The orientation `hprp` of the covariant component. -/
private lemma sq_hprp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2)]

/-- The orientation `hpht` of the covariant component. -/
private lemma sq_hpht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `hphr` of the covariant component. -/
private lemma sq_hphr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `hppt` of the covariant component. -/
private lemma sq_hppt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `hppr` of the covariant component. -/
private lemma sq_hppr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `hpph` of the covariant component. -/
private lemma sq_hpph (S : ToroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `pttr` of the covariant component. -/
private lemma sq_pttr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `ptth` of the covariant component. -/
private lemma sq_ptth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `pttp` of the covariant component. -/
private lemma sq_pttp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `ptrt` of the covariant component. -/
private lemma sq_ptrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `ptrh` of the covariant component. -/
private lemma sq_ptrh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `ptrp` of the covariant component. -/
private lemma sq_ptrp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `ptht` of the covariant component. -/
private lemma sq_ptht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `pthr` of the covariant component. -/
private lemma sq_pthr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0)]
  ring

/-- The orientation `pthp` of the covariant component. -/
private lemma sq_pthp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 1) (Sum.inr 2)]
  ring

/-- The orientation `ptpt` of the covariant component. -/
private lemma sq_ptpt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0)]
  ring

/-- The orientation `ptpr` of the covariant component. -/
private lemma sq_ptpr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `ptph` of the covariant component. -/
private lemma sq_ptph (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inl 0)
      (Sum.inr 2) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `prtr` of the covariant component. -/
private lemma sq_prtr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `prth` of the covariant component. -/
private lemma sq_prth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `prtp` of the covariant component. -/
private lemma sq_prtp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `prrt` of the covariant component. -/
private lemma sq_prrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `prrh` of the covariant component. -/
private lemma sq_prrh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `prrp` of the covariant component. -/
private lemma sq_prrp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `prht` of the covariant component. -/
private lemma sq_prht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `prhr` of the covariant component. -/
private lemma sq_prhr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `prhp` of the covariant component. -/
private lemma sq_prhp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2)]
  ring

/-- The orientation `prpt` of the covariant component. -/
private lemma sq_prpt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `prpr` of the covariant component. -/
private lemma sq_prpr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0)]
  ring

/-- The orientation `prph` of the covariant component. -/
private lemma sq_prph (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-- The orientation `phtr` of the covariant component. -/
private lemma sq_phtr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `phth` of the covariant component. -/
private lemma sq_phth (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `phtp` of the covariant component. -/
private lemma sq_phtp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `phrt` of the covariant component. -/
private lemma sq_phrt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 0)]
  ring

/-- The orientation `phrh` of the covariant component. -/
private lemma sq_phrh (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `phrp` of the covariant component. -/
private lemma sq_phrp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `phht` of the covariant component. -/
private lemma sq_phht (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 1)]
  ring

/-- The orientation `phhr` of the covariant component. -/
private lemma sq_phhr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1)]
  ring

/-- The orientation `phhp` of the covariant component. -/
private lemma sq_phhp (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2)]
  ring

/-- The orientation `phpt` of the covariant component. -/
private lemma sq_phpt (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2)]
  ring

/-- The orientation `phpr` of the covariant component. -/
private lemma sq_phpr (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0),
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2)]
  ring

/-- The orientation `phph` of the covariant component. -/
private lemma sq_phph (S : ToroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1) ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) (Sum.inr 1),
    S.toCoordinateMetric.covariantRiemannComp_skew_last x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 1)]
  ring

/-!

## C. The scalar as a sum of weighted squares

-/

/-- The Kretschmann scalar of the static toroidal metric as a sum of the seven nonvanishing
covariant components squared: the six components whose index pairs agree enter in the four
orientations of their indices and `R_{ξφηφ}`, whose index pairs are distinct, in the eight
orientations of its two pairs. -/
theorem kretschmann_eq_seven (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x (Sum.inl 0) (Sum.inl 0) *
          S.ginvComp x (Sum.inr 0) (Sum.inr 0) *
        S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
          (Sum.inl 0) (Sum.inr 0)) ^ 2 +
        (S.ginvComp x (Sum.inl 0) (Sum.inl 0) *
          S.ginvComp x (Sum.inr 1) (Sum.inr 1) *
        S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
          (Sum.inl 0) (Sum.inr 1)) ^ 2 +
        (S.ginvComp x (Sum.inl 0) (Sum.inl 0) *
          S.ginvComp x (Sum.inr 2) (Sum.inr 2) *
        S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
          (Sum.inl 0) (Sum.inr 2)) ^ 2 +
        (S.ginvComp x (Sum.inr 0) (Sum.inr 0) *
          S.ginvComp x (Sum.inr 1) (Sum.inr 1) *
        S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
          (Sum.inr 0) (Sum.inr 1)) ^ 2 +
        (S.ginvComp x (Sum.inr 0) (Sum.inr 0) *
          S.ginvComp x (Sum.inr 2) (Sum.inr 2) *
        S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
          (Sum.inr 0) (Sum.inr 2)) ^ 2 +
        (S.ginvComp x (Sum.inr 1) (Sum.inr 1) *
          S.ginvComp x (Sum.inr 2) (Sum.inr 2) *
        S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
          (Sum.inr 1) (Sum.inr 2)) ^ 2) +
      8 * (S.ginvComp x (Sum.inr 0) (Sum.inr 0) * S.ginvComp x (Sum.inr 1) (Sum.inr 1) *
        (S.ginvComp x (Sum.inr 2) (Sum.inr 2)) ^ 2 *
        S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
          (Sum.inr 1) (Sum.inr 2) ^ 2) := by
  have hdom : S.toCoordinateMetric.domain ∈ nhds x := regular_mem_nhds S x hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmann_eq]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [
sq_trrt S x,
    sq_trht S x,
    sq_trhr S x,
    sq_trpt S x,
    sq_trpr S x,
    sq_trph S x,
    sq_thtr S x hdom hgC2,
    sq_thrt S x hdom hgC2,
    sq_thht S x,
    sq_thhr S x,
    sq_thpt S x,
    sq_thpr S x,
    sq_thph S x,
    sq_tptr S x hdom hgC2,
    sq_tpth S x hdom hgC2,
    sq_tprt S x hdom hgC2,
    sq_tpht S x hdom hgC2,
    sq_tphr S x,
    sq_tppt S x,
    sq_tppr S x,
    sq_tpph S x,
    sq_rttr S x hdom hgC2,
    sq_rtth S x hdom hgC2,
    sq_rttp S x hdom hgC2,
    sq_rtrt S x hdom hgC2,
    sq_rtrh S x hdom hgC2,
    sq_rtrp S x hdom hgC2,
    sq_rtht S x hdom hgC2,
    sq_rthr S x hdom hgC2,
    sq_rthp S x hdom hgC2,
    sq_rtpt S x hdom hgC2,
    sq_rtpr S x hdom hgC2,
    sq_rtph S x hdom hgC2,
    sq_rhtr S x hdom hgC2,
    sq_rhth S x hdom hgC2,
    sq_rhtp S x hdom hgC2,
    sq_rhrt S x hdom hgC2,
    sq_rhht S x hdom hgC2,
    sq_rhhr S x,
    sq_rhpt S x hdom hgC2,
    sq_rhpr S x,
    sq_rhph S x,
    sq_rptr S x hdom hgC2,
    sq_rpth S x hdom hgC2,
    sq_rptp S x hdom hgC2,
    sq_rprt S x hdom hgC2,
    sq_rprh S x hdom hgC2,
    sq_rpht S x hdom hgC2,
    sq_rphr S x hdom hgC2,
    sq_rppt S x hdom hgC2,
    sq_rppr S x,
    sq_rpph S x,
    sq_httr S x hdom hgC2,
    sq_htth S x hdom hgC2,
    sq_http S x hdom hgC2,
    sq_htrt S x hdom hgC2,
    sq_htrh S x hdom hgC2,
    sq_htrp S x hdom hgC2,
    sq_htht S x hdom hgC2,
    sq_hthr S x hdom hgC2,
    sq_hthp S x hdom hgC2,
    sq_htpt S x hdom hgC2,
    sq_htpr S x hdom hgC2,
    sq_htph S x hdom hgC2,
    sq_hrtr S x hdom hgC2,
    sq_hrth S x hdom hgC2,
    sq_hrtp S x hdom hgC2,
    sq_hrrt S x hdom hgC2,
    sq_hrrh S x hdom hgC2,
    sq_hrrp S x hdom hgC2,
    sq_hrht S x hdom hgC2,
    sq_hrhr S x hdom hgC2,
    sq_hrhp S x hdom hgC2,
    sq_hrpt S x hdom hgC2,
    sq_hrpr S x hdom hgC2,
    sq_hrph S x hdom hgC2,
    sq_hptr S x hdom hgC2,
    sq_hpth S x hdom hgC2,
    sq_hptp S x hdom hgC2,
    sq_hprt S x hdom hgC2,
    sq_hprh S x hdom hgC2,
    sq_hprp S x hdom hgC2,
    sq_hpht S x hdom hgC2,
    sq_hphr S x hdom hgC2,
    sq_hppt S x hdom hgC2,
    sq_hppr S x hdom hgC2,
    sq_hpph S x,
    sq_pttr S x hdom hgC2,
    sq_ptth S x hdom hgC2,
    sq_pttp S x hdom hgC2,
    sq_ptrt S x hdom hgC2,
    sq_ptrh S x hdom hgC2,
    sq_ptrp S x hdom hgC2,
    sq_ptht S x hdom hgC2,
    sq_pthr S x hdom hgC2,
    sq_pthp S x hdom hgC2,
    sq_ptpt S x hdom hgC2,
    sq_ptpr S x hdom hgC2,
    sq_ptph S x hdom hgC2,
    sq_prtr S x hdom hgC2,
    sq_prth S x hdom hgC2,
    sq_prtp S x hdom hgC2,
    sq_prrt S x hdom hgC2,
    sq_prrh S x hdom hgC2,
    sq_prrp S x hdom hgC2,
    sq_prht S x hdom hgC2,
    sq_prhr S x hdom hgC2,
    sq_prhp S x hdom hgC2,
    sq_prpt S x hdom hgC2,
    sq_prpr S x hdom hgC2,
    sq_prph S x hdom hgC2,
    sq_phtr S x hdom hgC2,
    sq_phth S x hdom hgC2,
    sq_phtp S x hdom hgC2,
    sq_phrt S x hdom hgC2,
    sq_phrh S x hdom hgC2,
    sq_phrp S x hdom hgC2,
    sq_phht S x hdom hgC2,
    sq_phhr S x hdom hgC2,
    sq_phhp S x hdom hgC2,
    sq_phpt S x hdom hgC2,
    sq_phpr S x hdom hgC2,
    sq_phph S x hdom hgC2,
    self_first S x hdom hgC2,
    self_last,
    covariantRiemann_zero_trtth S x hx hcont hd hf hf',
    covariantRiemann_zero_trtph S x hx hcont hd hf hf',
    covariantRiemann_zero_trrth S x hx hcont hd hf hf',
    covariantRiemann_zero_trrph S x hx hcont hd hf hf',
    covariantRiemann_zero_trthph S x hx hcont hd hf hf',
    covariantRiemann_zero_tthtph S x hx hcont hd hf hf',
    covariantRiemann_zero_tthrth S x hx hcont hd hf hf',
    covariantRiemann_zero_tthrph S x hx hcont hd hf hf',
    covariantRiemann_zero_tththph S x hx hcont hd hf hf',
    covariantRiemann_zero_tphrth S x hx hcont hd hf hf',
    covariantRiemann_zero_tphrph S x hx hcont hd hf hf',
    covariantRiemann_zero_tphthph S x hx hcont hd hf hf',
    covariantRiemann_zero_rthrph S x hx hcont hd hf hf',
    covariantRiemann_zero_rththph S x hx hcont hd hf hf',
    ginvComp_tt,
    ginvComp_rr,
    ginvComp_thetatheta,
    ginvComp_phiphi]
  ring

/-!

## D. The value of the Kretschmann scalar

-/

/-- The Kretschmann scalar of the static toroidal metric, with the seven covariant components
replaced by their values. -/
theorem kretschmann_value (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x (Sum.inl 0) (Sum.inl 0) * S.ginvComp x (Sum.inr 0) (Sum.inr 0) *
          deriv (deriv S.metricFn) (radialCoord x) / 2) ^ 2 +
        (S.ginvComp x (Sum.inl 0) (Sum.inl 0) * S.ginvComp x (Sum.inr 1) (Sum.inr 1) *
          -(S.a ^ 2 * S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
          Real.sinh (radialCoord x) / (2 * S.conformal x ^ 3))) ^ 2 +
        (S.ginvComp x (Sum.inl 0) (Sum.inl 0) * S.ginvComp x (Sum.inr 2) (Sum.inr 2) *
          S.a ^ 2 * S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
          Real.sinh (radialCoord x) * (1 - Real.cosh (radialCoord x) *
          Real.cos (polarAngle x)) / (2 * S.conformal x ^ 3)) ^ 2 +
        (S.ginvComp x (Sum.inr 0) (Sum.inr 0) * S.ginvComp x (Sum.inr 1) (Sum.inr 1) *
          S.a ^ 2 * (deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
          S.conformal x / 2 + S.metricFn (radialCoord x) * (1 - Real.cosh (radialCoord x) *
          Real.cos (polarAngle x) - Real.sinh (radialCoord x) ^ 2)) /
          (S.metricFn (radialCoord x) * S.conformal x ^ 4)) ^ 2 +
        (S.ginvComp x (Sum.inr 0) (Sum.inr 0) * S.ginvComp x (Sum.inr 2) (Sum.inr 2) *
          S.a ^ 2 * (S.metricFn (radialCoord x) * Real.sinh (radialCoord x) ^ 2 * (2 -
          Real.cosh (radialCoord x) * Real.cos (polarAngle x) - Real.cos (polarAngle x) ^ 2) -
          deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * (1 -
          Real.cosh (radialCoord x) * Real.cos (polarAngle x)) * S.conformal x / 2) /
          (S.metricFn (radialCoord x) * S.conformal x ^ 4)) ^ 2 +
        (S.ginvComp x (Sum.inr 1) (Sum.inr 1) * S.ginvComp x (Sum.inr 2) (Sum.inr 2) *
          S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (1 - Real.cosh (radialCoord x) *
          Real.cos (polarAngle x)) * (S.a ^ 2 * S.metricFn (radialCoord x) -
          S.conformal x ^ 2) / S.conformal x ^ 6) ^ 2) +
      8 * (S.ginvComp x (Sum.inr 0) (Sum.inr 0) * S.ginvComp x (Sum.inr 1) (Sum.inr 1) *
        (S.ginvComp x (Sum.inr 2) (Sum.inr 2)) ^ 2 *
        (S.a ^ 2 * Real.sinh (radialCoord x) * Real.sin (polarAngle x) * (1 -
        Real.cosh (radialCoord x) * Real.cos (polarAngle x)) / S.conformal x ^ 4) ^ 2) := by
  rw [kretschmann_eq_seven S x hx hcont hd hf hf' hc2]
  simp only [covariantRiemann_trtr S x hx hcont hd hf hf',
    covariantRiemann_tthetathetat S x hx hcont hd hf,
    covariantRiemann_tphitphit S x hx hcont hd hf,
    covariantRiemann_rthetar S x hx hcont hd hf hf',
    covariantRiemann_rphirph S x hx hcont hd hf hf',
    covariantRiemann_thetaphithetaphi S x hx hcont hd hf hf',
    covariantRiemann_rphietaphi S x hx hcont hd hf hf']
  ring

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
