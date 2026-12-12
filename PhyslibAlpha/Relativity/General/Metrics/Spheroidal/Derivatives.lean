/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Coordinate derivatives of the static spheroidal metric

The partial derivatives `∂_μ g_{νρ}` of the four nonvanishing spheroidal components, as the API the
Christoffel symbols and the Riemann curvature are differentiated with.

## i. Overview

Every component of the spheroidal metric is built from the two chart coordinates, either directly
through the profile `f(ξ)` or through the spheroidal functions `sinh`, `cosh` and `sin` evaluated at
`ξ` and `η`. The partial derivative along a chart direction `μ` is therefore the ordinary
derivative of that one-variable function times the Kronecker symbol `δ_μ^ν` of the coordinate it
depends on, which is what `SpaceTime.deriv_comp_coord` supplies.

The four lemmas `deriv_gComp_tt`, `deriv_gComp_rr`, `deriv_gComp_thetatheta` and
`deriv_gComp_phiphi` record the result for an arbitrary direction `μ`, so the Christoffel symbols
and the curvature components can be differentiated without case-splitting on the coordinate.

## ii. Key results

- `SpheroidalMetric.deriv_gComp_tt`, `deriv_gComp_rr` : the derivatives of the time-time and radial
  components, through `f'` and `-f'`/`f²`.
- `SpheroidalMetric.deriv_gComp_thetatheta` : the derivative of `a²(sinh²ξ + sin²η)`.
- `SpheroidalMetric.deriv_gComp_phiphi` : the derivative of `a² sinh²ξ sin²η`.
- `SpheroidalMetric.contDiffAt_two_gComp` : the covariant components are `C²` at a regular point
  whose profile is.

## iii. Table of contents

- A. Derivatives of the chart coordinates
- B. Derivatives of the metric components
- C. Directional derivatives of the components
- D. Derivatives of the unfolded components
- E. Direction-generic derivatives of the scale factors
- F. Twice continuously differentiable components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spheroidal

namespace SpheroidalMetric

variable {x : SpaceTime 3}

/-!

## A. Derivatives of the chart coordinates

The spheroidal coordinates are the chart directions `Sum.inr 0` and `Sum.inr 1`, so their
derivatives are the corresponding Kronecker symbols.

-/

-- TODO(dedup): duplicate of `StaticSphericalMetric.differentiable_radius`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The spheroidal radial coordinate is differentiable: it is a coordinate projection. -/
lemma differentiableAt_radialCoord (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => radialCoord y) x := by
  have h : (fun y : SpaceTime 3 => radialCoord y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).differentiableAt

-- TODO(dedup): duplicate of `StaticSphericalMetric.differentiable_polar`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The spheroidal angular coordinate is differentiable: it is a coordinate projection. -/
lemma differentiableAt_polarAngle (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => polarAngle y) x := by
  have h : (fun y : SpaceTime 3 => polarAngle y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).differentiableAt

/-- The derivative of `sinh²ξ` in the direction `μ` is `2 sinh ξ cosh ξ` along `ξ`. -/
lemma deriv_sinh_sq (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x =
      2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (radialCoord x) := by
    have hd := (Real.hasDerivAt_sinh (radialCoord x)).pow 2
    convert hd using 1
    ring
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2) _ (Sum.inr 0) x h μ

-- TODO(dedup): duplicate of `StaticSphericalMetric.deriv_sin_sq`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The derivative of `sin²η` in the direction `μ` is `2 sin η cos η` along `η`. -/
lemma deriv_sin_sq (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x =
      2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
        (if μ = Sum.inr 1 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) (polarAngle x) := by
    have hd := (Real.hasDerivAt_sin (polarAngle x)).pow 2
    convert hd using 1
    ring
  simpa [polarAngle] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s ^ 2) _ (Sum.inr 1) x h μ

/-!

## B. Derivatives of the metric components

Each component depends on `ξ` through the profile or through `sinh²ξ`, and the angular components
depend on `η` through `sin²η`, so each derivative is supported on the corresponding direction.

-/

/-- The derivative of the time-time component `-f(ξ)`. -/
lemma deriv_gComp_tt (S : SpheroidalMetric) (i : Fin 1) (μ : Fin 1 ⊕ Fin 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  simpa [radialCoord, neg_mul] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h μ

/-- The derivative of the radial component `f(ξ)⁻¹`. -/
lemma deriv_gComp_rr (S : SpheroidalMetric) (μ : Fin 1 ⊕ Fin 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_rr S y)]
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h μ

/-- The derivative of the angular component `a²(sinh²ξ + sin²η)`. -/
lemma deriv_gComp_thetatheta (S : SpheroidalMetric) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          (if μ = Sum.inr 0 then 1 else 0) +
        2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
          (if μ = Sum.inr 1 then 1 else 0)) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    ((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x))).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    ((Real.differentiableAt_sin.comp x (differentiableAt_polarAngle x))).pow 2
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_thetatheta S y)]
  rw [show S.scale = fun y => S.a ^ 2 *
      (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul_at (f := fun y => Real.sinh (radialCoord y) ^ 2 +
    Real.sin (polarAngle y) ^ 2) μ (S.a ^ 2) (hsinh.add hsin)]
  congr 1
  rw [SpaceTime.deriv_add_at μ hsinh hsin, deriv_sinh_sq, deriv_sin_sq]

/-- The derivative of the axial component `a² sinh²ξ sin²η`. -/
lemma deriv_gComp_phiphi (S : SpheroidalMetric) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 *
        ((2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
            (if μ = Sum.inr 0 then 1 else 0)) * Real.sin (polarAngle x) ^ 2 +
          Real.sinh (radialCoord x) ^ 2 *
            (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
              (if μ = Sum.inr 1 then 1 else 0))) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    ((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x))).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    ((Real.differentiableAt_sin.comp x (differentiableAt_polarAngle x))).pow 2
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  rw [show S.axialScale = fun y => S.a ^ 2 *
      (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul_at (f := fun y => Real.sinh (radialCoord y) ^ 2 *
    Real.sin (polarAngle y) ^ 2) μ (S.a ^ 2) (hsinh.mul hsin)]
  congr 1
  rw [SpaceTime.deriv_mul_at μ hsinh hsin, deriv_sinh_sq, deriv_sin_sq]

/-!

## C. Directional derivatives of the components

The Christoffel symbols are built from named directions, so the derivatives are also recorded with
the direction fixed: along `ξ` for the components the radial coordinate drives, along `η` for the
ones the angular coordinate drives. These are the forms the symbols and the curvature components
are rewritten with, and having no Kronecker symbol left in them removes every `if` from those
proofs.

-/

/-- The derivative of `g_tt` along the radial coordinate. -/
lemma deriv_gComp_tt_radial (S : SpheroidalMetric) {x : SpaceTime 3} (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) := by
  rw [deriv_gComp_tt (x := x) S i (Sum.inr 0) hf]
  simp only [ite_true, mul_one]

/-- The derivative of `g_ξξ` along the radial coordinate. -/
lemma deriv_gComp_rr_radial (S : SpheroidalMetric) {x : SpaceTime 3}
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  rw [deriv_gComp_rr (x := x) S (Sum.inr 0) hf hf0]
  simp only [ite_true, mul_one]

/-- The derivative of `g_ηη = a²(sinh²ξ + sin²η)` along the radial coordinate. -/
lemma deriv_gComp_thetatheta_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) := by
  rw [deriv_gComp_thetatheta (x := x) S (Sum.inr 0)]
  have h : ((Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1) = False := by simp
  simp only [h, ite_true, ite_false, mul_one, mul_zero, add_zero]

/-- The derivative of `g_ηη = a²(sinh²ξ + sin²η)` along the angular coordinate. -/
lemma deriv_gComp_thetatheta_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) := by
  rw [deriv_gComp_thetatheta (x := x) S (Sum.inr 1)]
  have h : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simp only [h, ite_false, ite_true, mul_one, mul_zero, zero_add]

/-- The derivative of `g_φφ = a² sinh²ξ sin²η` along the radial coordinate. -/
lemma deriv_gComp_phiphi_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) := by
  rw [deriv_gComp_phiphi (x := x) S (Sum.inr 0)]
  have h : ((Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1) = False := by simp
  simp only [h, ite_true, ite_false, mul_one, mul_zero, add_zero]

/-- The derivative of `g_φφ = a² sinh²ξ sin²η` along the angular coordinate. -/
lemma deriv_gComp_phiphi_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * (2 * Real.sin (polarAngle x) *
        Real.cos (polarAngle x))) := by
  rw [deriv_gComp_phiphi (x := x) S (Sum.inr 1)]
  have h : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simp only [h, ite_false, ite_true, mul_one, mul_zero]
  ring

/-!

## D. Derivatives of the unfolded components

`christoffel_eq` unfolds `gComp` and then differentiates the resulting explicit functions, so the
derivatives are also recorded in that unfolded shape: of `-(f(ξ))`, of `f(ξ)⁻¹`, of the angular
scale `a²(sinh²ξ + sin²η)` and of the axial one `a² sinh²ξ sin²η`, along each of the three
directions.

This duplicates the section above in form, but not in usefulness: the packaged `gComp` lemmas are
what the hand-written symbols are proved with, and these are what the case analysis over the
index triple consumes.

-/

/-- `∂_ξ (-f(ξ)) = -f'`. -/
lemma deriv_neg_metricFn_radial (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x =
      -(deriv S.metricFn (radialCoord x)) := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h (Sum.inr 0)

/-- `∂_η (-f(ξ)) = 0`. -/
lemma deriv_neg_metricFn_polar (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h
    (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_t` of a function of `ξ` alone vanishes. -/
lemma deriv_neg_metricFn_time (S : SpheroidalMetric) (x : SpaceTime 3) (j : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inl j) (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h
    (Sum.inl j)
  have hne : ((Sum.inl j : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_ξ f(ξ)⁻¹ = -f'/f²`. -/
lemma deriv_inv_metricFn_radial (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h (Sum.inr 0)

/-- `∂_η f(ξ)⁻¹ = 0`. -/
lemma deriv_inv_metricFn_polar (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h
    (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_t` of a function of `ξ` alone vanishes, in the inverse form. -/
lemma deriv_inv_metricFn_time (S : SpheroidalMetric) (x : SpaceTime 3) (j : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inl j) (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h
    (Sum.inl j)
  have hne : ((Sum.inl j : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_ξ a²(sinh²ξ + sin²η) = a²·2 sinh ξ cosh ξ`. -/
lemma deriv_scale_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) := by
  simpa only [scale, axialScale, gComp, spatialDiag, reduceIte, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceFinMk] using deriv_gComp_thetatheta_radial S x

/-- `∂_η a²(sinh²ξ + sin²η) = a²·2 sin η cos η`. -/
lemma deriv_scale_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) := by
  simpa only [scale, axialScale, gComp, spatialDiag, reduceIte, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceFinMk] using deriv_gComp_thetatheta_polar S x

/-- `∂_ξ a² sinh²ξ sin²η = a²·2 sinh ξ cosh ξ sin²η`. -/
lemma deriv_axialScale_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) := by
  simpa only [scale, axialScale, gComp, spatialDiag, reduceIte, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceFinMk] using deriv_gComp_phiphi_radial S x

/-- `∂_η a² sinh²ξ sin²η = a² sinh²ξ·2 sin η cos η`. -/
lemma deriv_axialScale_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
        (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) := by
  simpa only [scale, axialScale, gComp, spatialDiag, reduceIte, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.reduceFinMk] using deriv_gComp_phiphi_polar S x

/-!

## E. Direction-generic derivatives of the scale factors

The closed-form table of `Spheroidal/Tables.lean` is proved by a case analysis over the index
triple, so it consumes each of the four quantities `-f(ξ)`, `f(ξ)⁻¹`, `a²(sinh²ξ + sin²η)` and
`a² sinh²ξ sin²η` differentiated in a generic direction, with the result supported on the
directions the quantity depends on.

-/

/-- `∂_μ (-f(ξ))` vanishes away from the radial direction. -/
lemma deriv_neg_metricFn_ne (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h μ
  have hne : ((μ : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp [hμ]
  simpa [radialCoord, hne] using key

/-- `∂_μ (-f(ξ))` is `-f'` radially and vanishes otherwise. -/
lemma deriv_neg_metricFn_any (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x =
      -(deriv S.metricFn (radialCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_neg_metricFn_radial S x hf
  · rw [deriv_neg_metricFn_ne S x hf μ hξ]
    simp [hξ]

/-- `∂_μ (f(ξ)⁻¹)` vanishes away from the radial direction. -/
lemma deriv_inv_metricFn_ne (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2)
      (radialCoord x) := hf.hasDerivAt.inv hf0
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h μ
  have hne : ((μ : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp [hμ]
  simpa [radialCoord, hne] using key

/-- `∂_μ (f(ξ)⁻¹)` is `-f'/f²` radially and vanishes otherwise. -/
lemma deriv_inv_metricFn_any (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_inv_metricFn_radial S x hf hf0
  · rw [deriv_inv_metricFn_ne S x hf hf0 μ hξ]
    simp [hξ]

/-- `∂_μ f'(ξ)` vanishes away from the radial direction. -/
lemma deriv_deriv_metricFn_ne (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => deriv S.metricFn (radialCoord y)) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => deriv S.metricFn s)
      (deriv (deriv S.metricFn) (radialCoord x)) (radialCoord x) := hf'.hasDerivAt
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s) _
    (Sum.inr 0) x h μ
  have hne : ((μ : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp [hμ]
  simpa [radialCoord, hne] using key

/-- `∂_μ f'(ξ)` is `f''` radially and vanishes in the other directions. -/
lemma deriv_deriv_metricFn_any (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => deriv S.metricFn (radialCoord y)) x =
      deriv (deriv S.metricFn) (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    have h : HasDerivAt (fun s : ℝ => deriv S.metricFn s)
        (deriv (deriv S.metricFn) (radialCoord x)) (radialCoord x) := hf'.hasDerivAt
    have key := SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s) _
      (Sum.inr 0) x h (Sum.inr 0)
    simpa [radialCoord] using key
  · rw [deriv_deriv_metricFn_ne S x hf' μ hξ]
    simp [hξ]

/-- `∂_μ a²(sinh²ξ + sin²η)` vanishes away from the two chart directions. -/
lemma deriv_scale_ne (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x = 0 := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_polarAngle x)).pow 2
  have h1 : ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x = 0 := by
    simpa [hξ] using deriv_sinh_sq (x := x) μ
  have h2 : ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x = 0 := by
    simpa [hη] using deriv_sin_sq (x := x) μ
  have hA : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) hsinh, h1, mul_zero]
  have hB : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sin (polarAngle y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) hsin, h2, mul_zero]
  have hAB : ∂_ μ (fun y : SpaceTime 3 =>
      S.a ^ 2 * Real.sinh (radialCoord y) ^ 2 + S.a ^ 2 * Real.sin (polarAngle y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_add_at μ (hsinh.const_mul _) (hsin.const_mul _), hA, hB]
    ring
  simpa only [mul_add] using hAB

/-- `∂_μ a² sinh²ξ sin²η` vanishes away from the two chart directions. -/
lemma deriv_axialScale_ne (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x = 0 := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_polarAngle x)).pow 2
  have h1 : ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x = 0 := by
    simpa [hξ] using deriv_sinh_sq (x := x) μ
  have h2 : ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x = 0 := by
    simpa [hη] using deriv_sin_sq (x := x) μ
  have hA : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) hsinh, h1, mul_zero]
  have hAB : ∂_ μ (fun y : SpaceTime 3 => (S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) *
      Real.sin (polarAngle y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_mul_at μ (hsinh.const_mul _) hsin, hA, h2]
    ring
  simpa only [mul_assoc] using hAB

/-- `∂_μ a²(sinh²ξ + sin²η)` along the two chart directions and zero otherwise. -/
lemma deriv_scale_any (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x))
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))
       else 0) := by
  change ∂_ μ (fun y : SpaceTime 3 =>
    S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x = _
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_scale_radial S x
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_scale_polar S x
    · rw [deriv_scale_ne S x μ hξ hη]
      simp [hξ, hη]

/-- `∂_μ a² sinh²ξ sin²η` along the two chart directions and zero otherwise. -/
lemma deriv_axialScale_any (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2)
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
          (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))
       else 0) := by
  change ∂_ μ (fun y : SpaceTime 3 =>
    S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x = _
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_axialScale_radial S x
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_axialScale_polar S x
    · rw [deriv_axialScale_ne S x μ hξ hη]
      simp [hξ, hη]

/-!

## F. Twice continuously differentiable components

The covariant Riemann curvature of a `C²` metric obeys its algebraic symmetries, so the
Kretschmann scalar of the chart needs the metric components to be `C²`.

-/

-- TODO(dedup): duplicate of `StaticSphericalMetric.differentiable_radius`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The spheroidal radial coordinate is `C²`: it is a coordinate projection. -/
lemma contDiffAt_two_radialCoord (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => radialCoord y) x := by
  have h : (fun y : SpaceTime 3 => radialCoord y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  fun_prop

-- TODO(dedup): duplicate of `StaticSphericalMetric.differentiable_polar`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The spheroidal angular coordinate is `C²`: it is a coordinate projection. -/
lemma contDiffAt_two_polarAngle (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => polarAngle y) x := by
  have h : (fun y : SpaceTime 3 => polarAngle y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  fun_prop

/-- A `C²` profile read through the radial coordinate is `C²`. -/
lemma contDiffAt_two_metricFn_radial (S : SpheroidalMetric) (x : SpaceTime 3)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
  hc2.comp x (contDiffAt_two_radialCoord x)

/-- The common scale `a²(sinh²ξ + sin²η)` is `C²`. -/
lemma contDiffAt_two_scale (S : SpheroidalMetric) (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x := by
  have hsinh : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sinh (radialCoord y)) x :=
    Real.contDiff_sinh.contDiffAt.comp x (contDiffAt_two_radialCoord x)
  have hsin : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sin (polarAngle y)) x :=
    Real.contDiff_sin.contDiffAt.comp x (contDiffAt_two_polarAngle x)
  have h : (fun y : SpaceTime 3 => S.scale y) =
      fun y => S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2) := rfl
  rw [h]
  exact ContDiffAt.mul contDiffAt_const ((hsinh.pow 2).add (hsin.pow 2))

/-- The axial scale `a² sinh²ξ sin²η` is `C²`. -/
lemma contDiffAt_two_axialScale (S : SpheroidalMetric) (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x := by
  have hsinh : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sinh (radialCoord y)) x :=
    Real.contDiff_sinh.contDiffAt.comp x (contDiffAt_two_radialCoord x)
  have hsin : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sin (polarAngle y)) x :=
    Real.contDiff_sin.contDiffAt.comp x (contDiffAt_two_polarAngle x)
  have h : (fun y : SpaceTime 3 => S.axialScale y) =
      fun y => S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) := rfl
  rw [h]
  exact ContDiffAt.mul contDiffAt_const ((hsinh.pow 2).mul (hsin.pow 2))

/-- The covariant metric components are `C²` at a regular point whose profile is. -/
lemma contDiffAt_two_gComp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ∀ i j, ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.gComp y i j) x := by
  have hf : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    contDiffAt_two_metricFn_radial S x hc2
  have hscale : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x :=
    contDiffAt_two_scale S x
  have haxial : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x :=
    contDiffAt_two_axialScale S x
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gComp, spatialDiag, Sum.elim_inl, Sum.elim_inr, reduceIte, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | exact contDiffAt_const
      | exact hf.neg
      | exact hf.inv hx.1
      | exact hscale
      | exact haxial

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
