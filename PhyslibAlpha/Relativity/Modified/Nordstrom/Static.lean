/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
public import PhyslibAlpha.Relativity.Modified.Nordstrom.Basic

/-!

# Static point-mass profiles in Nordström scalar gravity

The static spherical point-mass scalar profile `1 - G M / r`, its conformally flat metric, and
its Newtonian weak-field expansion.

## i. Overview

A static point source of mass `M` in Nordström's scalar theory is described by the radial profile
`φ(r) = 1 - G M / r`. The conformal metric `φ² η` has `g_tt = φ²` and spatial components `-φ²`,
so at weak field `g_tt = 1 - 2 G M / r + (G M / r)²`. On the exterior region where `G M < r` the
scalar factor is positive and the metric retains Lorentzian signature; the chart is regular
wherever `φ` does not vanish.

## ii. Key results

- `pointMassScalar`, `pointMassSpacetime` : the static point-mass scalar profile and its
  conformally flat spacetime.
- `pointMassSpacetime_metric_gComp`, `pointMass_metric_tt`, `pointMass_metric_spatial` : the
  metric components `g_tt = φ²` and `g_ii = -φ²`.
- `pointMass_metric_tt_eq_newtonian` : the weak-field Newtonian expansion of `g_tt`.
- `pointMass_metric_lorentzian` : preservation of Lorentzian signature where `φ ≠ 0`.
- `NordstromSpacetime.staticFrequencyRatio`, `NordstromSpacetime.staticRedshift` : the
  static-clock frequency ratio and gravitational redshift of a Nordström spacetime.
- `pointMass_staticRedshift_pos` : positive gravitational redshift from a point-mass emitter
  to a static observer at larger radius.

## iii. Table of contents

- A. The static point-mass profile and its metric
- B. Positivity, regularity and Newtonian limit
- C. Static-clock redshift

## iv. References

* G. Nordström, *Zur Theorie der Gravitation vom Standpunkt des Relativitätsprinzips*, Annalen der
  Physik 347, pp. 533-554 (1913). [ref: Nordstrom1913]
* A. Einstein and A. D. Fokker, *Die Nordströmsche Gravitationstheorie vom Standpunkt des absoluten
  Differentialkalküls*, Annalen der Physik 349, pp. 321-328 (1914). [ref: EinsteinFokker1914]

-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Nordstrom

open CoordinateMetric SpaceTime Metrics.Spherical

/-!
## A. The static point-mass profile and its metric

The conformal factor is the radial Newtonian profile `1 - G M / r`; the physical metric is the
conformal rescaling `φ² η` already packaged in `NordstromSpacetime`.
-/

/-- The static point-mass scalar profile `φ(r) = 1 - G M / r` on the spherical radial coordinate
`r = radius x`. -/
noncomputable def pointMassScalar (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) : ℝ :=
  1 - (G : ℝ) * M / radius x

/-- The Nordström spacetime of a static point mass with the scalar profile `1 - G M / r`. -/
noncomputable def pointMassSpacetime (G : GravitationalConstant) (M : ℝ) : NordstromSpacetime :=
  ⟨pointMassScalar G M⟩

/-- The scalar field of `pointMassSpacetime` is `1 - G M / r`. -/
lemma pointMassSpacetime_φ (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) :
    (pointMassSpacetime G M).φ x = 1 - (G : ℝ) * M / radius x :=
  rfl

/-- The covariant metric components of the static point-mass spacetime are `φ² η_{μν}`. -/
lemma pointMassSpacetime_metric_gComp (G : GravitationalConstant) (M : ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (pointMassSpacetime G M).metric.gComp x μ ν =
      pointMassScalar G M x ^ 2 * minkowskiMatrix μ ν := by
  rw [NordstromSpacetime.metric_gComp, Metrics.Conformal.gComp_minkowski]
  rfl

/-- The contravariant metric components of the static point-mass spacetime are `φ⁻² η^{μν}`. -/
lemma pointMassSpacetime_metric_ginvComp (G : GravitationalConstant) (M : ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (pointMassSpacetime G M).metric.ginvComp x μ ν =
      (pointMassScalar G M x ^ 2)⁻¹ * minkowskiMatrix μ ν := by
  rw [NordstromSpacetime.metric_ginvComp, Metrics.Conformal.ginvComp_minkowski]
  rfl

/-- The time-time metric component of the static point-mass spacetime is `φ²`. -/
lemma pointMass_metric_tt (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) :
    (pointMassSpacetime G M).metric.gComp x (Sum.inl 0) (Sum.inl 0) =
      pointMassScalar G M x ^ 2 := by
  rw [pointMassSpacetime_metric_gComp]
  simp

/-- The spatial diagonal metric components of the static point-mass spacetime are `-φ²`. -/
lemma pointMass_metric_spatial (G : GravitationalConstant) (M : ℝ)
    (x : SpaceTime 3) (i : Fin 3) :
    (pointMassSpacetime G M).metric.gComp x (Sum.inr i) (Sum.inr i) =
      -pointMassScalar G M x ^ 2 := by
  rw [pointMassSpacetime_metric_gComp]
  simp

/-!
## B. Positivity, regularity and Newtonian limit

The radial scalar factor is positive on the exterior region `G M < r`, the metric domain is
precisely the set where that factor is nonzero, and expanding the square exhibits the Newtonian
`1 - 2 G M / r` term with the expected order-`(G M / r)²` relativistic correction.
-/

/-- The scalar field of the point-mass spacetime is vanishing exactly where `1 - G M / r = 0`. -/
lemma pointMassSpacetime_metric_domain (G : GravitationalConstant) (M : ℝ) :
    (pointMassSpacetime G M).metric.domain =
      {x : SpaceTime 3 | 1 - (G : ℝ) * M / radius x ≠ 0} := by
  rw [NordstromSpacetime.metric_domain]
  rfl

/-- On the exterior region `0 ≤ G M < r`, the point-mass scalar profile is positive. -/
lemma pointMassScalar_pos (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hGM : 0 ≤ (G : ℝ) * M) (hr : (G : ℝ) * M < radius x) :
    0 < pointMassScalar G M x := by
  unfold pointMassScalar
  have hrpos : 0 < radius x := lt_of_le_of_lt hGM hr
  have hdiv : (G : ℝ) * M / radius x < 1 := (div_lt_one hrpos).mpr hr
  linarith

/-- The weak-field expansion of `g_tt` for the static point-mass spacetime:
`g_tt = 1 - 2 G M / r + (G M / r)²`, with the Newtonian term `-2 G M / r` and the quadratic
relativistic correction. -/
lemma pointMass_metric_tt_eq_newtonian (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) :
    (pointMassSpacetime G M).metric.gComp x (Sum.inl 0) (Sum.inl 0) =
      1 - 2 * ((G : ℝ) * M / radius x) + ((G : ℝ) * M / radius x) ^ 2 := by
  rw [pointMass_metric_tt]
  unfold pointMassScalar
  ring

/-- The static point-mass spacetime is Lorentzian wherever its scalar factor is nonzero. -/
lemma pointMass_metric_lorentzian (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hφ : pointMassScalar G M x ≠ 0) :
    0 < (pointMassSpacetime G M).metric.gComp x (Sum.inl 0) (Sum.inl 0) ∧
      ∀ i : Fin 3, (pointMassSpacetime G M).metric.gComp x (Sum.inr i) (Sum.inr i) < 0 := by
  have hsq : 0 < pointMassScalar G M x ^ 2 := sq_pos_of_ne_zero hφ
  constructor
  · rw [pointMass_metric_tt]
    exact hsq
  · intro i
    rw [pointMass_metric_spatial]
    linarith

/-!
## C. Static-clock redshift

For a static spacetime the proper time of a static clock at `x` scales with `φ(x)`, so the ratio of
observed to emitted frequencies is `φ(emitter) / φ(observer)`. The gravitational redshift is
`z = φ(observer) / φ(emitter) - 1`; for the point-mass profile it is positive for an emitter
outside the horizon and an observer at larger radius.
-/

/-- Static-clock frequency ratio `ν_obs / ν_em = φ(emitter) / φ(observer)` between two spacetime
points in a Nordström spacetime. -/
noncomputable def NordstromSpacetime.staticFrequencyRatio (N : NordstromSpacetime)
    (emitter observer : SpaceTime 3) : ℝ :=
  N.φ emitter / N.φ observer

/-- Gravitational redshift `z = ν_em / ν_obs - 1 = φ(observer) / φ(emitter) - 1` of a static
emitter observed by a static observer in a Nordström spacetime. -/
noncomputable def NordstromSpacetime.staticRedshift (N : NordstromSpacetime)
    (emitter observer : SpaceTime 3) : ℝ :=
  N.φ observer / N.φ emitter - 1

/-- The redshift definition satisfies `1 + z = φ(observer) / φ(emitter)`. -/
lemma NordstromSpacetime.one_add_staticRedshift (N : NordstromSpacetime)
    (emitter observer : SpaceTime 3) :
    1 + N.staticRedshift emitter observer = N.φ observer / N.φ emitter := by
  unfold NordstromSpacetime.staticRedshift
  ring

/-- For a static point mass, an emitter outside the horizon and an observer at larger radius
measure a positive gravitational redshift. -/
lemma pointMass_staticRedshift_pos (G : GravitationalConstant) (M : ℝ)
    (emitter observer : SpaceTime 3) (hGM : 0 < (G : ℝ) * M)
    (hsurf : (G : ℝ) * M < radius emitter) (hro : radius emitter < radius observer) :
    0 < (pointMassSpacetime G M).staticRedshift emitter observer := by
  have hrem : 0 < radius emitter := lt_trans hGM hsurf
  have hrobs : 0 < radius observer := lt_trans hrem hro
  have hφem : 0 < pointMassScalar G M emitter :=
    pointMassScalar_pos G M emitter hGM.le hsurf
  have hdivlt : (G : ℝ) * M / radius observer < (G : ℝ) * M / radius emitter := by
    rw [div_lt_div_iff₀ hrobs hrem]
    exact mul_lt_mul_of_pos_left hro hGM
  have hdiff : 0 < pointMassScalar G M observer - pointMassScalar G M emitter := by
    unfold pointMassScalar
    linarith
  unfold NordstromSpacetime.staticRedshift pointMassSpacetime
  have hred : pointMassScalar G M observer / pointMassScalar G M emitter - 1 =
      (pointMassScalar G M observer - pointMassScalar G M emitter) /
        pointMassScalar G M emitter := by
    field_simp [hφem.ne']
  rw [hred]
  exact div_pos hdiff hφem

end Nordstrom

end Modified

end GeneralRelativity
