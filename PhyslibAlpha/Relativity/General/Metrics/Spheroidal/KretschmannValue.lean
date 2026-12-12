/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.KretschmannReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Value of the Kretschmann scalar of the static spheroidal metric

The Kretschmann scalar of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² +
a² sinh²ξ sin²η dφ²`, in terms of the profile and its first two derivatives.

## i. Overview

`SpheroidalMetric.kretschmann_eq` writes the scalar as a sum over the four covariant indices of a
diagonal weight times the square of a covariant Riemann component. The covariant components of the
chart are the seven values of `Spheroidal/KretschmannReduction.lean`, and the fourteen patterns of
that file are the only ones that vanish; every other index quadruple repeats an index inside a
pair.

Section A records the neighbourhood facts the algebraic symmetries of the curvature need, and the
two lemmas stating that a repeated index inside a pair annihilates a component. Section B rewrites
each surviving orientation of the seven nonvanishing components into the orientation in which its
value is stated: the symmetries of the curvature only change the sign, so the squares agree.
Section C collapses the sum: each of the six components whose index pairs agree survives in four
orientations and `R_{ξφηφ}`, whose index pairs are distinct, in eight, which gives the scalar as a
sum of seven weighted squares. Section D substitutes the seven values.

## ii. Key results

- `SpheroidalMetric.regular_mem_nhds` : the regular chart is a neighbourhood of each of its
        points.
- `SpheroidalMetric.kretschmann_eq_seven` : the Kretschmann scalar as a sum of the seven
  nonvanishing components squared, weighted by the inverse metric.
- `SpheroidalMetric.kretschmann_value` : the same sum with the seven component values substituted.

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

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-! The four chart directions, written short so that the statements below stay on one line. -/

local notation "idxT" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "idxR" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "idxH" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "idxP" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

/-!

## A. The regular chart and repeated indices

The algebraic symmetries of `CoordinateMetric.covariantRiemannComp` ask for a `C²` metric on a
neighbourhood of the point, and the spheroidal chart is regular on `S.regular`.

-/

-- TODO(dedup): duplicate of `StaticSphericalMetric.eventually_regular`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The regular chart of the metric is a neighbourhood of each of its points. -/
lemma regular_mem_nhds (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) : S.regular ∈ nhds x := by
  have hf : ContinuousAt (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    ContinuousAt.comp hcont (contDiffAt_two_radialCoord x).continuousAt
  have hs : ContinuousAt (fun y : SpaceTime 3 => S.scale y) x :=
    (contDiffAt_two_scale S x).continuousAt
  have ha : ContinuousAt (fun y : SpaceTime 3 => S.axialScale y) x :=
    (contDiffAt_two_axialScale S x).continuousAt
  exact (hf.eventually_ne hx.1).and ((hs.eventually_ne hx.2.1).and (ha.eventually_ne hx.2.2))

/-- A covariant component whose first pair repeats an index vanishes. -/
private lemma self_first (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x)
    (ρ μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.covariantRiemannComp x ρ ρ μ ν = 0 := by
  have h := S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 ρ ρ μ ν
  linarith

/-- A covariant component whose second pair repeats an index vanishes. -/
private lemma self_last (S : SpheroidalMetric) (x : SpaceTime 3) (ρ σ μ : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.covariantRiemannComp x ρ σ μ μ = 0 := by
  have h := S.toCoordinateMetric.covariantRiemannComp_skew_last x ρ σ μ μ
  linarith
/-!

## B. Orientations of the covariant components

Swapping the indices of a pair, or exchanging the two pairs, only changes the sign of a component,
so its square is the same in every orientation. Each lemma below carries one orientation of one of
the twenty-one index patterns to the orientation in which `Spheroidal/KretschmannReduction.lean`
states its value.

-/

private lemma sq_trrt (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxR ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxR idxT]
  ring

private lemma sq_trht (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxH idxT]
  ring

private lemma sq_trhr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxH idxR]
  ring

private lemma sq_trpt (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxP idxT]
  ring

private lemma sq_trpr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxP idxR]
  ring

private lemma sq_trph (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxP idxH]
  ring

private lemma sq_thtr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]

private lemma sq_thrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]
  ring

private lemma sq_thht (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxH idxT]
  ring

private lemma sq_thhr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxH idxR]
  ring

private lemma sq_thpt (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxP idxT]
  ring

private lemma sq_thpr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxP idxR]
  ring

private lemma sq_thph (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxP idxH]
  ring

private lemma sq_tptr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]

private lemma sq_tpth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]

private lemma sq_tprt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]
  ring

private lemma sq_tpht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]
  ring

private lemma sq_tphr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxH idxR]
  ring

private lemma sq_tppt (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxP idxT]
  ring

private lemma sq_tppr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxP idxR]
  ring

private lemma sq_tpph (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxP idxH]
  ring

private lemma sq_rttr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxR ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxT idxR]
  ring

private lemma sq_rtth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxT idxH]
  ring

private lemma sq_rttp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxT idxP]
  ring

private lemma sq_rtrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxR ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxR idxT]
  ring

private lemma sq_rtrh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxR idxH]
  ring

private lemma sq_rtrp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxR idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxR idxP]
  ring

private lemma sq_rtht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxH idxT]
  ring

private lemma sq_rthr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxH idxR]
  ring

private lemma sq_rthp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxH idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxH idxP]
  ring

private lemma sq_rtpt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxP idxT]
  ring

private lemma sq_rtpr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxP idxR]
  ring

private lemma sq_rtph (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxT idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxP idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxP idxH]
  ring

private lemma sq_rhtr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]

private lemma sq_rhth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]

private lemma sq_rhtp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]

private lemma sq_rhrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]
  ring

private lemma sq_rhht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]
  ring

private lemma sq_rhhr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxH idxR]
  ring

private lemma sq_rhpt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]
  ring

private lemma sq_rhpr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxP idxR]
  ring

private lemma sq_rhph (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxP idxH]
  ring

private lemma sq_rptr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]

private lemma sq_rpth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]

private lemma sq_rptp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]

private lemma sq_rprt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]
  ring

private lemma sq_rprh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]

private lemma sq_rpht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]
  ring

private lemma sq_rphr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]
  ring

private lemma sq_rppt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]
  ring

private lemma sq_rppr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxP idxR]
  ring

private lemma sq_rpph (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxP idxH]
  ring

private lemma sq_httr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxT idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]
  ring

private lemma sq_htth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxT idxH]
  ring

private lemma sq_http (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxT idxP]
  ring

private lemma sq_htrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]
  ring

private lemma sq_htrh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxR idxH]
  ring

private lemma sq_htrp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxR idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxR idxP]
  ring

private lemma sq_htht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxH idxT]
  ring

private lemma sq_hthr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxH idxR]
  ring

private lemma sq_hthp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxH idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxH idxP]
  ring

private lemma sq_htpt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxP idxT]
  ring

private lemma sq_htpr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxP idxR]
  ring

private lemma sq_htph (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxT idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxP idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxP idxH]
  ring

private lemma sq_hrtr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxT idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]
  ring

private lemma sq_hrth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxT idxH,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]
  ring

private lemma sq_hrtp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxT idxP,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]
  ring

private lemma sq_hrrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]
  ring

private lemma sq_hrrh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxR idxH]
  ring

private lemma sq_hrrp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxR idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxR idxP]
  ring

private lemma sq_hrht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]
  ring

private lemma sq_hrhr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxH idxR]
  ring

private lemma sq_hrhp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxH idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxH idxP]
  ring

private lemma sq_hrpt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]
  ring

private lemma sq_hrpr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxP idxR]
  ring

private lemma sq_hrph (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxR idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxP idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxH idxP idxH]
  ring

private lemma sq_hptr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]

private lemma sq_hpth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]

private lemma sq_hptp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]

private lemma sq_hprt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]
  ring

private lemma sq_hprh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]

private lemma sq_hprp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxR idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]

private lemma sq_hpht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]
  ring

private lemma sq_hphr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]
  ring

private lemma sq_hppt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]
  ring

private lemma sq_hppr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]
  ring

private lemma sq_hpph (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxP idxH]
  ring

private lemma sq_pttr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxT idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]
  ring

private lemma sq_ptth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxT idxH,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]
  ring

private lemma sq_pttp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxT idxP]
  ring

private lemma sq_ptrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]
  ring

private lemma sq_ptrh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxR idxH]
  ring

private lemma sq_ptrp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxR idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxR idxP]
  ring

private lemma sq_ptht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]
  ring

private lemma sq_pthr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxH idxR]
  ring

private lemma sq_pthp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxH idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxH idxP]
  ring

private lemma sq_ptpt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxP idxT]
  ring

private lemma sq_ptpr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxP idxR]
  ring

private lemma sq_ptph (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxT idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxP idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxP idxP idxH]
  ring

private lemma sq_prtr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxT idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]
  ring

private lemma sq_prth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxT idxH,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]
  ring

private lemma sq_prtp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxT idxP,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]
  ring

private lemma sq_prrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]
  ring

private lemma sq_prrh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxR idxH,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]
  ring

private lemma sq_prrp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxR idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxR idxP]
  ring

private lemma sq_prht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]
  ring

private lemma sq_prhr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]
  ring

private lemma sq_prhp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxH idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxH idxP]
  ring

private lemma sq_prpt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]
  ring

private lemma sq_prpr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxR idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxP idxR]
  ring

private lemma sq_prph (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxR idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxP idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxP idxP idxH]
  ring

private lemma sq_phtr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxT idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxT idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]
  ring

private lemma sq_phth (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxT idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxT idxH,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]
  ring

private lemma sq_phtp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxT idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxT idxP,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]
  ring

private lemma sq_phrt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxR idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxR idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]
  ring

private lemma sq_phrh (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxR idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxR idxH,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]
  ring

private lemma sq_phrp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxR idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxR idxP,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]
  ring

private lemma sq_phht (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxH idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxH idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]
  ring

private lemma sq_phhr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxH idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxH idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]
  ring

private lemma sq_phhp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxH idxP ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxH idxP]
  ring

private lemma sq_phpt (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxP idxT ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxP idxT,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]
  ring

private lemma sq_phpr (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxP idxR ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxP idxR,
    S.toCoordinateMetric.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]
  ring

private lemma sq_phph (S : SpheroidalMetric) (x : SpaceTime 3)
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxP idxH idxP idxH ^ 2 =
      S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxH idxP ^ 2 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxP idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxP idxP idxH]
  ring

/-! The six orientations whose value is stated in another orientation of the same index class. -/

/-- The square of `R_{tξtη}` vanishes. -/
private lemma zero_trth (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxT idxR idxT idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxT idxT idxH,
    covariantRiemann_xitetat S x hx hcont hd hf hf']
  ring

/-- The square of `R_{tξξη}` vanishes. -/
private lemma zero_trrh (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxR idxH,
    covariantRiemann_txietaxi S x hx hcont hd hf]
  ring

/-- The square of `R_{tξtφ}` vanishes. -/
private lemma zero_trtp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxT idxR idxT idxP,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxT idxT idxP,
    covariantRiemann_xitphit S x hx hcont hd hf hf']
  ring

/-- The square of `R_{tξξφ}` vanishes. -/
private lemma zero_trrp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxR idxP,
    covariantRiemann_txiphixi S x hx hcont hd hf]
  ring

/-- The square of `R_{tηtφ}` vanishes. -/
private lemma zero_thtp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxT idxH idxT idxP,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxT idxT idxP,
    covariantRiemann_etatphit S x hx hcont hd hf]
  ring

/-- The square of `R_{tηηφ}` vanishes. -/
private lemma zero_thhp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxH idxP,
    covariantRiemann_tetapheta S x hx hcont hd hf]
  ring

/-!

## C. The scalar as a sum of weighted squares

-/

/-- The Kretschmann scalar of the static spheroidal metric as a sum of the seven nonvanishing
covariant components squared: the six components whose index pairs agree enter in the four
orientations of their indices and `R_{ξφηφ}`, whose index pairs are distinct, in the eight
orientations of its two pairs. -/
lemma kretschmann_eq_seven (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x idxT idxT *
          S.ginvComp x idxR idxR *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxR
          idxT idxR) ^ 2 +
        (S.ginvComp x idxT idxT *
          S.ginvComp x idxH idxH *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxH
          idxT idxH) ^ 2 +
        (S.ginvComp x idxT idxT *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxP
          idxT idxP) ^ 2 +
        (S.ginvComp x idxR idxR *
          S.ginvComp x idxH idxH *
        S.toCoordinateMetric.covariantRiemannComp x idxR idxH
          idxR idxH) ^ 2 +
        (S.ginvComp x idxR idxR *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxR idxP
          idxR idxP) ^ 2 +
        (S.ginvComp x idxH idxH *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxH idxP
          idxH idxP) ^ 2) +
      8 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
        (S.ginvComp x idxP idxP) ^ 2 *
        S.toCoordinateMetric.covariantRiemannComp x idxR idxP
          idxH idxP ^ 2) := by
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
    zero_trth S x hx hcont hd hf hf' hdom hgC2,
    zero_trrh S x hx hcont hd hf,
    zero_trtp S x hx hcont hd hf hf' hdom hgC2,
    zero_trrp S x hx hcont hd hf,
    zero_thtp S x hx hcont hd hf hdom hgC2,
    zero_thhp S x hx hcont hd hf,
    covariantRiemann_txietaphi S x hx hcont hd hf,
    covariantRiemann_tetaxieta S x hx hcont hd hf,
    covariantRiemann_tetaxiphi S x hx hcont hd hf,
    covariantRiemann_tphixieta S x hx hcont hd hf,
    covariantRiemann_tphixiphi S x hx hcont hd hf,
    covariantRiemann_tphietaphi S x hx hcont hd hf,
    covariantRiemann_xietaxiphi S x hx hcont hd hf,
    covariantRiemann_xietaetaphi S x hx hcont hd hf,
    ginvComp_tt,
    ginvComp_rr,
    ginvComp_thetatheta,
    ginvComp_phiphi]
  ring

/-!

## D. The value of the Kretschmann scalar

-/

/-- The Kretschmann scalar of the static spheroidal metric, with the seven covariant components
replaced by their values. -/
lemma kretschmann_value (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x idxT idxT * S.ginvComp x idxR idxR *
          (deriv (deriv S.metricFn) (radialCoord x) / 2)) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxH idxH *
          (S.a ^ 2 * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) * Real.sinh (radialCoord x) / 2)) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
          (S.a ^ 2 * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) * Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2 / 2)) ^ 2 +
        (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
          (-(S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh
        (radialCoord x) ^ 2) - S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a
        ^ 2
        * Real.cosh (radialCoord x) ^ 2 + S.metricFn (radialCoord x) * (S.metricFn (radialCoord
        x))⁻¹ * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale
        x)⁻¹ + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 * S.a ^ 2 * deriv
        S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (1
        / 2)
        - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh
        (radialCoord x) * Real.cosh (radialCoord x))) ^ 2 +
        (S.ginvComp x idxR idxR * S.ginvComp x idxP idxP *
          (-(S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh
        (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2) - S.metricFn (radialCoord x) *
        (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
        (polarAngle x) ^ 2 + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^
        4 *
        Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x)
        ^ 4
        * (S.axialScale x)⁻¹ + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
        S.a
        ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh
        (radialCoord
        x) * Real.sin (polarAngle x) ^ 2 * (1 / 2) - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
        deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2)) ^ 2 +
        (S.ginvComp x idxH idxH * S.ginvComp x idxP idxP *
          (S.scale x * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 - S.scale x * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ *
        Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) + S.scale x * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 4 * Real.cos (polarAngle
        x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ * (S.axialScale x)⁻¹ - S.scale x ^
        2 *
        S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^
        2 +
        S.scale x ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
        (S.scale x)⁻¹ ^ 2)) ^ 2) +
      8 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
        (S.ginvComp x idxP idxP) ^ 2 *
        (-(S.a ^ 4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) / S.scale x)) ^ 2) := by
  rw [kretschmann_eq_seven S x hx hcont hd hf hf' hc2]
  simp only [covariantRiemann_ttrtr S x hx hcont hd hf hf',
    covariantRiemann_tthetattheta S x hx hcont hd hf,
    covariantRiemann_tphitphi S x hx hcont hd hf,
    covariantRiemann_xietaxieta S x hx hcont hd hf,
    covariantRiemann_xiphixiphi S x hx hcont hd hf,
    covariantRiemann_etaphietaphi S x hx hcont hd hf,
    covariantRiemann_xiphietaphi S x hx hcont hd hf]

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
