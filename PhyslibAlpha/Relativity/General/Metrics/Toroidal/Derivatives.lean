/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Coordinate derivatives of the static toroidal metric

The partial derivatives `∂_μ g_{νρ}` of the four nonvanishing toroidal components, as the API the
Christoffel symbols of the chart are built from.

## i. Overview

Unlike the spheroidal, parabolic and hyperboloidal charts, the toroidal scales are not products of
one-variable factors. Both are built from the conformal factor `D = cosh ξ - cos η`, which depends
on the two chart coordinates at once:

`A² = a²/D²`, `B² = a² sinh²ξ/D²`.

So a partial derivative of a scale vanishes in neither spatial direction, and no derivative can be
read off from `SpaceTime.deriv_comp_coord` alone, which only reaches a one-variable function of a
single coordinate. The work is therefore staged: the derivative of `D` in each direction, then of
`D²`, then — through the inverse rule `SpaceTime.deriv_inv_at` — of the scale itself.

## ii. Key results

- `ToroidalMetric.differentiableAt_radialCoord`, `differentiableAt_polarAngle` : the chart
  coordinates are differentiable.
- `ToroidalMetric.differentiableAt_conformal`, `deriv_conformal_radial`,
  `deriv_conformal_polar` : the conformal factor `cosh ξ - cos η` and its two derivatives.
- `ToroidalMetric.deriv_sinh_sq_radial`, `deriv_sinh_sq_polar` : the derivatives of `sinh²ξ`.
- `ToroidalMetric.deriv_scale_radial`, `deriv_scale_polar` : `∂_ξ A² = -2a² sinh ξ/D³` and
  `∂_η A² = -2a² sin η/D³`.
- `ToroidalMetric.deriv_axialScale_radial`, `deriv_axialScale_polar` : `∂_ξ B² =
  2a² sinh ξ(1 - cosh ξ cos η)/D³` and `∂_η B² = -2a² sinh²ξ sin η/D³`.
- `ToroidalMetric.deriv_cosh_ne`, `deriv_cos_ne`, `deriv_sinh_sq_ne` : the chart coordinates have
  vanishing derivative in the other directions, and `deriv_scale_ne`, `deriv_axialScale_ne` the same
  for the two scales.
- `ToroidalMetric.deriv_gComp_rr_radial`, `deriv_gComp_tt_radial` : the radial derivatives of the
  static pair, `∂_ξ f⁻¹ = -f'/f²` and `∂_ξ (-f) = -f'`; `deriv_gComp_rr_ne`, `deriv_gComp_tt_ne`
  their vanishing derivative in every other direction.
- `ToroidalMetric.deriv_gComp_thetatheta_radial`, `deriv_gComp_thetatheta_polar`,
  `deriv_gComp_phiphi_radial`, `deriv_gComp_phiphi_polar` : the same four statements for the metric
  components `g_ηη` and `g_φφ`, in the form the Christoffel symbols consume them.
- `ToroidalMetric.deriv_zero` : an off-diagonal component has vanishing derivative.
- `ToroidalMetric.deriv_metricFn_neg`, `deriv_inv_metricFn`, `deriv_scale_any`,
  `deriv_axialScale_any` : the component derivatives in a single direction-generic form, with the
  Kronecker delta of the direction written out, which is what the closed-form Christoffel table
  consumes.
- `ToroidalMetric.contDiffAt_two_gComp` : the covariant components are `C²` at a regular point whose
  radial profile is, so the algebraic symmetries of the curvature apply there.

## iii. Table of contents

- A. The chart coordinates and the conformal factor
- B. Derivatives of the scales
- C. Metric components
- D. Direction-generic component derivatives
- E. Twice continuously differentiable components

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The chart coordinates and the conformal factor

The conformal factor `D = cosh ξ - cos η` is what makes this chart different: it is the one
quantity in the family that mixes the two coordinates additively.

-/

/-- The toroidal radial coordinate is differentiable: it is a coordinate projection. -/
lemma differentiableAt_radialCoord (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => radialCoord y) x := by
  have h : (fun y : SpaceTime 3 => radialCoord y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).differentiableAt

/-- The toroidal angular coordinate is differentiable: it is a coordinate projection. -/
lemma differentiableAt_polarAngle (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => polarAngle y) x := by
  have h : (fun y : SpaceTime 3 => polarAngle y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).differentiableAt

/-- The conformal factor `D = cosh ξ - cos η` is differentiable. -/
lemma differentiableAt_conformal (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) x :=
  (Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x)).sub
    (Real.differentiableAt_cos.comp x (differentiableAt_polarAngle x))

/-- `∂_ξ cosh ξ = sinh ξ`. -/
lemma deriv_cosh_radial (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.cosh (radialCoord y)) x =
      Real.sinh (radialCoord x) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (radialCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (radialCoord x)) (Sum.inr 0)
  simpa [radialCoord] using h

/-- `∂_η cosh ξ = 0`. -/
lemma deriv_cosh_polar (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.cosh (radialCoord y)) x = 0 := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (radialCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (radialCoord x)) (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using h

/-- `∂_η cos η = -sin η`. -/
lemma deriv_cos_polar (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.cos (polarAngle y)) x =
      -Real.sin (polarAngle x) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (polarAngle x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (polarAngle x)) (Sum.inr 1)
  simpa [polarAngle] using h

/-- `∂_ξ cos η = 0`. -/
lemma deriv_cos_radial (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.cos (polarAngle y)) x = 0 := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (polarAngle x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (polarAngle x)) (Sum.inr 0)
  have hne : ((Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1) = False := by simp
  simpa [polarAngle, hne] using h

/-- `∂_μ cosh ξ = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_cosh_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cosh (radialCoord y)) x = 0 := by
  have hd := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (radialCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (radialCoord x)) μ
  simp only [h] at hd
  simpa [radialCoord] using hd

/-- `∂_μ cos η = 0` for any direction `μ` other than `η`. -/
lemma deriv_cos_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (h : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cos (polarAngle y)) x = 0 := by
  have hd := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (polarAngle x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (polarAngle x)) μ
  simp only [h] at hd
  simpa [polarAngle] using hd

/-- `∂_μ sinh²ξ = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_sinh_sq_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x = 0 := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (radialCoord x) :=
    ((Real.hasDerivAt_sinh (radialCoord x)).pow 2).congr_deriv (by norm_num)
  have hcomp := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (Sum.inr 0) x hd μ
  simp only [h] at hcomp
  simpa [radialCoord] using hcomp

/-- `∂_ξ (cosh ξ - cos η) = sinh ξ`. -/
lemma deriv_conformal_radial (x : SpaceTime 3) :
    ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) x =
      Real.sinh (radialCoord x) := by
  rw [SpaceTime.deriv_sub_at (Sum.inr 0)
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (polarAngle y))
    (Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x))
    (Real.differentiableAt_cos.comp x (differentiableAt_polarAngle x)),
    deriv_cosh_radial, deriv_cos_radial, sub_zero]

/-- `∂_η (cosh ξ - cos η) = sin η`. -/
lemma deriv_conformal_polar (x : SpaceTime 3) :
    ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) x =
      Real.sin (polarAngle x) := by
  rw [SpaceTime.deriv_sub_at (Sum.inr 1)
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (polarAngle y))
    (Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x))
    (Real.differentiableAt_cos.comp x (differentiableAt_polarAngle x)),
    deriv_cosh_polar, deriv_cos_polar, zero_sub, neg_neg]

/-- `∂_μ cosh ξ = sinh ξ` in the radial direction and zero in the other three. -/
lemma deriv_cosh_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cosh (radialCoord y)) x =
      Real.sinh (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (radialCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (radialCoord x)) μ
  simpa only [radialCoord] using h

/-- `∂_μ sinh ξ = cosh ξ` in the radial direction and zero in the other three. -/
lemma deriv_sinh_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y)) x =
      Real.cosh (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s) (Real.cosh (radialCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_sinh (radialCoord x)) μ
  simpa only [radialCoord] using h

/-- `∂_μ cos η = -sin η` in the angular direction and zero in the other three. -/
lemma deriv_cos_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cos (polarAngle y)) x =
      -Real.sin (polarAngle x) * (if μ = Sum.inr 1 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (polarAngle x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (polarAngle x)) μ
  simpa only [polarAngle] using h

/-- `∂_μ sin η = cos η` in the angular direction and zero in the other three. -/
lemma deriv_sin_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y)) x =
      Real.cos (polarAngle x) * (if μ = Sum.inr 1 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s) (Real.cos (polarAngle x))
    (Sum.inr 1) x (Real.hasDerivAt_sin (polarAngle x)) μ
  simpa only [polarAngle] using h

/-- `∂_μ sinh²ξ = 2 sinh ξ cosh ξ` in the radial direction and zero in the other three. -/
lemma deriv_sinh_sq_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x =
      2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (radialCoord x) :=
    ((Real.hasDerivAt_sinh (radialCoord x)).pow 2).congr_deriv (by norm_num)
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (Sum.inr 0) x hd μ
  simpa only [radialCoord] using h

/-- The conformal factor is constant in the time and azimuthal directions. -/
lemma deriv_conformal_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) - Real.cos (polarAngle y)) x = 0 := by
  rw [SpaceTime.deriv_sub_at μ
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (polarAngle y))
    (Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x))
    (Real.differentiableAt_cos.comp x (differentiableAt_polarAngle x)),
    deriv_cosh_ne x μ hξ, deriv_cos_ne x μ hη, sub_zero]

/-- `∂_μ (cosh ξ - cos η)` in every direction: `sinh ξ` along `ξ` and `sin η` along `η`. -/
lemma deriv_conformal_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) - Real.cos (polarAngle y)) x =
      Real.sinh (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) +
        Real.sin (polarAngle x) * (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_sub_at μ
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (polarAngle y))
    (Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x))
    (Real.differentiableAt_cos.comp x (differentiableAt_polarAngle x)),
    deriv_cosh_any, deriv_cos_any]
  simp only [neg_mul, sub_neg_eq_add]

/-!

## B. Derivatives of the scales

-/

/-- `∂_ξ A² = -2a² sinh ξ/D³`, for `D = cosh ξ - cos η`. -/
lemma deriv_scale_radial (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.scale y) x =
      -(2 * S.a ^ 2 * Real.sinh (radialCoord x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hdf : ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x =
      2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) *
        Real.sinh (radialCoord x) := by
    have hmul := SpaceTime.deriv_mul_at (Sum.inr 0)
      (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y))
      (g := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) hDd hDd
    simp only [pow_two]
    rw [hmul, deriv_conformal_radial]
    ring
  change ∂_ (Sum.inr 0) (fun y : SpaceTime 3 =>
      S.a ^ 2 * ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x =
    -(2 * S.a ^ 2 * Real.sinh (radialCoord x)) /
      (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
  rw [SpaceTime.deriv_const_mul_at
      (f := fun y : SpaceTime 3 =>
        ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹)
      (Sum.inr 0) (S.a ^ 2) (hf.inv hf0),
    SpaceTime.deriv_inv_at (Sum.inr 0) hf hf0, hdf]
  field_simp

/-- `∂_η sinh²ξ = 0`. -/
lemma deriv_sinh_sq_polar (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x = 0 := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (radialCoord x) :=
    ((Real.hasDerivAt_sinh (radialCoord x)).pow 2).congr_deriv (by norm_num)
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (Sum.inr 0) x hd (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using h

/-- `∂_η A² = -2a² sin η/D³`, for `D = cosh ξ - cos η`. -/
lemma deriv_scale_polar (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.scale y) x =
      -(2 * S.a ^ 2 * Real.sin (polarAngle x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hdf : ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x =
      2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) *
        Real.sin (polarAngle x) := by
    have hmul := SpaceTime.deriv_mul_at (Sum.inr 1)
      (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y))
      (g := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) hDd hDd
    simp only [pow_two]
    rw [hmul, deriv_conformal_polar]
    ring
  change ∂_ (Sum.inr 1) (fun y : SpaceTime 3 =>
      S.a ^ 2 * ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x =
    -(2 * S.a ^ 2 * Real.sin (polarAngle x)) /
      (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
  rw [SpaceTime.deriv_const_mul_at
      (f := fun y : SpaceTime 3 =>
        ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹)
      (Sum.inr 1) (S.a ^ 2) (hf.inv hf0),
    SpaceTime.deriv_inv_at (Sum.inr 1) hf hf0, hdf]
  field_simp

/-- `∂_η B² = -2a² sinh²ξ sin η/D³`, for `D = cosh ξ - cos η`. -/
lemma deriv_axialScale_polar (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.axialScale y) x =
      -(2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hg : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x :=
    (((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2)).const_mul
      (S.a ^ 2)
  have hdf : ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) (Sum.inr 1) (S.a ^ 2)
      ((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2),
      deriv_sinh_sq_polar, mul_zero]
  have hdg : ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x =
      -(2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) *
        Real.sin (polarAngle x)) /
        ((Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2) ^ 2 := by
    have hsq : ∂_ (Sum.inr 1)
        (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x =
        2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) *
          Real.sin (polarAngle x) := by
      have hmul := SpaceTime.deriv_mul_at (Sum.inr 1)
        (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y))
        (g := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) hDd hDd
      simp only [pow_two]
      rw [hmul, deriv_conformal_polar]
      ring
    rw [SpaceTime.deriv_inv_at (Sum.inr 1) hf hf0, hsq]
  change ∂_ (Sum.inr 1) (fun y : SpaceTime 3 =>
      S.a ^ 2 * Real.sinh (radialCoord y) ^ 2 *
        ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x =
    -(2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x)) /
      (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
  rw [SpaceTime.deriv_mul_at (Sum.inr 1)
    (f := fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2)
    (g := fun y : SpaceTime 3 =>
      ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) hg (hf.inv hf0),
    hdf, hdg]
  field_simp
  ring

/-- `∂_ξ sinh²ξ = 2 sinh ξ cosh ξ`. -/
lemma deriv_sinh_sq_radial (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x =
      2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (radialCoord x) :=
    ((Real.hasDerivAt_sinh (radialCoord x)).pow 2).congr_deriv (by norm_num)
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (Sum.inr 0) x hd (Sum.inr 0)
  simpa [radialCoord] using h

/-- `∂_ξ B² = 2a² sinh ξ(1 - cosh ξ cos η)/D³`, for `D = cosh ξ - cos η`.

The factor `1 - cosh ξ cos η` is the `cosh²ξ - sinh²ξ = 1` identity written into the chart
variables: it is what distinguishes this scale from the axial scales of the other charts, whose
radial derivative is a plain product. -/
lemma deriv_axialScale_radial (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.axialScale y) x =
      2 * S.a ^ 2 * Real.sinh (radialCoord x) *
          (1 - Real.cosh (radialCoord x) * Real.cos (polarAngle x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hg : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x :=
    (((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2)).const_mul
      (S.a ^ 2)
  have hdf : ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x =
      2 * S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) := by
    rw [SpaceTime.deriv_const_mul_at
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) (Sum.inr 0) (S.a ^ 2)
      ((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2),
      deriv_sinh_sq_radial]
    ring
  have hdg : ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x =
      -(2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) *
        Real.sinh (radialCoord x)) /
        ((Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2) ^ 2 := by
    have hsq : ∂_ (Sum.inr 0)
        (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x =
        2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) *
          Real.sinh (radialCoord x) := by
      have hmul := SpaceTime.deriv_mul_at (Sum.inr 0)
        (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y))
        (g := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) hDd hDd
      simp only [pow_two]
      rw [hmul, deriv_conformal_radial]
      ring
    rw [SpaceTime.deriv_inv_at (Sum.inr 0) hf hf0, hsq]
  change ∂_ (Sum.inr 0) (fun y : SpaceTime 3 =>
      S.a ^ 2 * Real.sinh (radialCoord y) ^ 2 *
        ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x =
    2 * S.a ^ 2 * Real.sinh (radialCoord x) *
        (1 - Real.cosh (radialCoord x) * Real.cos (polarAngle x)) /
      (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
  rw [SpaceTime.deriv_mul_at (Sum.inr 0)
    (f := fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2)
    (g := fun y : SpaceTime 3 =>
      ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) hg (hf.inv hf0),
    hdf, hdg]
  have hkey : Real.cosh (radialCoord x) *
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) - Real.sinh (radialCoord x) ^ 2 =
      1 - Real.cosh (radialCoord x) * Real.cos (polarAngle x) := by
    linear_combination Real.cosh_sq_sub_sinh_sq (radialCoord x)
  field_simp
  linear_combination (S.a ^ 2 * Real.sinh (radialCoord x)) * hkey

/-- The angular scale does not depend on a direction `μ` other than `ξ` and `η`, so its derivative
there vanishes. -/
lemma deriv_scale_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x = 0 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hdf : ∂_ μ
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x = 0 := by
    have hmul := SpaceTime.deriv_mul_at μ
      (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y))
      (g := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) hDd hDd
    have hsub : ∂_ μ
        (fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) x = 0 := by
      rw [SpaceTime.deriv_sub_at μ
        (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y))
        (g := fun y : SpaceTime 3 => Real.cos (polarAngle y))
        (Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x))
        (Real.differentiableAt_cos.comp x (differentiableAt_polarAngle x)),
        deriv_cosh_ne x μ hξ, deriv_cos_ne x μ hη, sub_zero]
    simp only [pow_two]
    rw [hmul, hsub]
    ring
  change ∂_ μ (fun y : SpaceTime 3 =>
      S.a ^ 2 * ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x = 0
  rw [SpaceTime.deriv_const_mul_at
      (f := fun y : SpaceTime 3 =>
        ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹)
      μ (S.a ^ 2) (hf.inv hf0),
    SpaceTime.deriv_inv_at μ hf hf0, hdf]
  ring

/-- The axial scale does not depend on a direction `μ` other than `ξ` and `η`. -/
lemma deriv_axialScale_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x = 0 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hg : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x :=
    (((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2)).const_mul
      (S.a ^ 2)
  have hdf : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) μ (S.a ^ 2)
      ((Real.differentiableAt_sinh.comp x (differentiableAt_radialCoord x)).pow 2),
      deriv_sinh_sq_ne x μ hξ, mul_zero]
  have hdg : ∂_ μ
      (fun y : SpaceTime 3 =>
        ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x = 0 := by
    have hsq : ∂_ μ
        (fun y : SpaceTime 3 =>
          (Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2) x = 0 := by
      have hmul := SpaceTime.deriv_mul_at μ
        (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y))
        (g := fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) hDd hDd
      have hsub : ∂_ μ
          (fun y : SpaceTime 3 => Real.cosh (radialCoord y) - Real.cos (polarAngle y)) x = 0 := by
        rw [SpaceTime.deriv_sub_at μ
          (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y))
          (g := fun y : SpaceTime 3 => Real.cos (polarAngle y))
          (Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x))
          (Real.differentiableAt_cos.comp x (differentiableAt_polarAngle x)),
          deriv_cosh_ne x μ hξ, deriv_cos_ne x μ hη, sub_zero]
      simp only [pow_two]
      rw [hmul, hsub]
      ring
    rw [SpaceTime.deriv_inv_at μ hf hf0, hsq]
    ring
  change ∂_ μ (fun y : SpaceTime 3 =>
      S.a ^ 2 * Real.sinh (radialCoord y) ^ 2 *
        ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) x = 0
  rw [SpaceTime.deriv_mul_at μ
    (f := fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2)
    (g := fun y : SpaceTime 3 =>
      ((Real.cosh (radialCoord y) - Real.cos (polarAngle y)) ^ 2)⁻¹) hg (hf.inv hf0),
    hdf, hdg]
  ring

/-!

## C. Metric components

The scale derivatives restated on the metric components themselves, together with the vanishing of
the off-diagonal derivatives. The Christoffel symbols are written against this form.

-/

/-- `∂_μ g_tt = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_gComp_tt_ne (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (μ : Fin 1 ⊕ Fin 3) (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  have hderiv : HasDerivAt (fun s : ℝ => -(S.metricFn s))
      (-(deriv S.metricFn (radialCoord x))) (radialCoord x) := hf.hasDerivAt.neg
  have hcomp := SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x
    hderiv μ
  simp only [h] at hcomp
  simpa [radialCoord] using hcomp

/-- `∂_μ g_ξξ = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_gComp_rr_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_rr S y)]
  have hderiv : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  have hcomp := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x
    hderiv μ
  simp only [h] at hcomp
  simpa [radialCoord] using hcomp

/-- `∂_ξ g_ξξ = -f'/f²`. -/
lemma deriv_gComp_rr_radial (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (Filter.Eventually.of_forall fun y => gComp_rr S y)]
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h (Sum.inr 0)

/-- `∂_ξ g_tt = -f'`. -/
lemma deriv_gComp_tt_radial (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h (Sum.inr 0)

/-- `∂_μ g_ηη = 0` for any direction `μ` other than `ξ` and `η`. -/
lemma deriv_gComp_thetatheta_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x = 0 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) = fun y => S.scale y := by
    funext y
    simp [gComp, spatialDiag]
  rw [h]
  exact deriv_scale_ne S x μ hD hξ hη

/-- `∂_μ g_φφ = 0` for any direction `μ` other than `ξ` and `η`. -/
lemma deriv_gComp_phiphi_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x = 0 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) =
      fun y => S.axialScale y := by
    funext y
    simp [gComp, spatialDiag]
  rw [h]
  exact deriv_axialScale_ne S x μ hD hξ hη

/-- `∂_ξ g_ηη = -2a² sinh ξ/D³`. -/
lemma deriv_gComp_thetatheta_radial (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      -(2 * S.a ^ 2 * Real.sinh (radialCoord x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) =
      fun y => S.scale y := by
    funext y
    simp [gComp, spatialDiag]
  rw [h]
  exact deriv_scale_radial S x hD

/-- `∂_η g_ηη = -2a² sin η/D³`. -/
lemma deriv_gComp_thetatheta_polar (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      -(2 * S.a ^ 2 * Real.sin (polarAngle x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) =
      fun y => S.scale y := by
    funext y
    simp [gComp, spatialDiag]
  rw [h]
  exact deriv_scale_polar S x hD

/-- `∂_ξ g_φφ = 2a² sinh ξ(1 - cosh ξ cos η)/D³`. -/
lemma deriv_gComp_phiphi_radial (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      2 * S.a ^ 2 * Real.sinh (radialCoord x) *
          (1 - Real.cosh (radialCoord x) * Real.cos (polarAngle x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) =
      fun y => S.axialScale y := by
    funext y
    simp [gComp, spatialDiag]
  rw [h]
  exact deriv_axialScale_radial S x hD

/-- `∂_η g_φφ = -2a² sinh²ξ sin η/D³`. -/
lemma deriv_gComp_phiphi_polar (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      -(2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x)) /
        (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) =
      fun y => S.axialScale y := by
    funext y
    simp [gComp, spatialDiag]
  rw [h]
  exact deriv_axialScale_polar S x hD

/-- An off-diagonal metric component is identically zero, so its derivative vanishes. -/
lemma deriv_gComp_zero (S : ToroidalMetric) (x : SpaceTime 3)
    (μ α β : Fin 1 ⊕ Fin 3) (h : α ≠ β) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y α β) x = 0 := by
  have hf : (fun y : SpaceTime 3 => S.gComp y α β) = fun _ => 0 := by
    funext y
    simp [gComp, h]
  rw [hf]
  exact SpaceTime.deriv_const_at μ 0 x

/-!

## D. Direction-generic component derivatives

After the component functions are unfolded, `g_tt` is `-f ∘ ξ` and `g_ξξ` is `(f ∘ ξ)⁻¹`, and the
two scales stay opaque. The Christoffel table needs the derivative of each of these in an arbitrary
direction, with the direction dependence written out as a Kronecker delta; that is the form the
entries of the table are read off from.

-/

/-- `∂_μ (-f ∘ ξ) = -f'` in the radial direction and zero otherwise. -/
lemma deriv_metricFn_neg (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => -S.metricFn (radialCoord y)) x =
      -(deriv S.metricFn (radialCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => -S.metricFn s) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  have := SpaceTime.deriv_comp_coord (fun s : ℝ => -S.metricFn s) _ (Sum.inr 0) x h μ
  simpa only [radialCoord, mul_comm] using this

/-- `∂_μ (f ∘ ξ)⁻¹ = -f'/f²` in the radial direction and zero otherwise. -/
lemma deriv_inv_metricFn (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  have := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h μ
  simpa only [radialCoord, mul_comm] using this

/-- `∂_ξ a²/D² = -2a² sinh ξ/D³`, `∂_η a²/D² = -2a² sin η/D³`, and zero otherwise. -/
lemma deriv_scale_any (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x =
      (if μ = Sum.inr 0 then
        -(2 * S.a ^ 2 * Real.sinh (radialCoord x)) /
          (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
       else if μ = Sum.inr 1 then
        -(2 * S.a ^ 2 * Real.sin (polarAngle x)) /
          (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
       else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_scale_radial S x hD
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_scale_polar S x hD
    · simp only [hξ, hη]
      exact deriv_scale_ne S x μ hD hξ hη

/-- `∂_ξ a² sinh²ξ/D² = 2a² sinh ξ(1 - cosh ξ cos η)/D³`, `∂_η a² sinh²ξ/D² =
-2a² sinh²ξ sin η/D³`, and zero otherwise. -/
lemma deriv_axialScale_any (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (radialCoord x) - Real.cos (polarAngle x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x =
      (if μ = Sum.inr 0 then
        2 * S.a ^ 2 * Real.sinh (radialCoord x) *
            (1 - Real.cosh (radialCoord x) * Real.cos (polarAngle x)) /
          (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
       else if μ = Sum.inr 1 then
        -(2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x)) /
          (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3
       else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_axialScale_radial S x hD
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_axialScale_polar S x hD
    · simp only [hξ, hη]
      exact deriv_axialScale_ne S x μ hD hξ hη

/-- `∂_μ (f ∘ ξ) = f'` in the radial direction and zero otherwise. -/
lemma deriv_metricFn_any (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x =
      deriv S.metricFn (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord S.metricFn (deriv S.metricFn (radialCoord x))
    (Sum.inr 0) x hf.hasDerivAt μ
  simpa only [radialCoord] using h

/-!

## E. Twice continuously differentiable components

The covariant Riemann curvature of a `C²` metric obeys its algebraic symmetries, so the
Kretschmann scalar of the chart needs the metric components to be `C²`.

-/

/-- The toroidal radial coordinate is `C²`: it is a coordinate projection. -/
lemma contDiffAt_two_radialCoord (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => radialCoord y) x := by
  have h : (fun y : SpaceTime 3 => radialCoord y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  fun_prop

/-- The toroidal angular coordinate is `C²`: it is a coordinate projection. -/
lemma contDiffAt_two_polarAngle (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => polarAngle y) x := by
  have h : (fun y : SpaceTime 3 => polarAngle y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  fun_prop

/-- The conformal factor `D = cosh ξ - cos η` is `C²`. -/
lemma contDiffAt_two_conformal (S : ToroidalMetric) (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.conformal y) x := by
  have hc : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.cosh (radialCoord y)) x :=
    Real.contDiff_cosh.contDiffAt.comp x (contDiffAt_two_radialCoord x)
  have hs : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.cos (polarAngle y)) x :=
    Real.contDiff_cos.contDiffAt.comp x (contDiffAt_two_polarAngle x)
  simpa only [conformal] using hc.sub hs

/-- A `C²` profile read through the radial coordinate is `C²`. -/
lemma contDiffAt_two_metricFn_radial (S : ToroidalMetric) (x : SpaceTime 3)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
  hc2.comp x (contDiffAt_two_radialCoord x)

/-- The covariant metric components are `C²` at a regular point whose profile is. -/
lemma contDiffAt_two_gComp (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ∀ i j, ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.gComp y i j) x := by
  have hf : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    contDiffAt_two_metricFn_radial S x hc2
  have hsinh : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sinh (radialCoord y)) x :=
    Real.contDiff_sinh.contDiffAt.comp x (contDiffAt_two_radialCoord x)
  have hD : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.conformal y) x :=
    contDiffAt_two_conformal S x
  have hD2 : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => (S.conformal y) ^ 2) x := hD.pow 2
  have hD2ne : (S.conformal x) ^ 2 ≠ 0 := pow_ne_zero 2 (conformal_ne_zero S hx)
  have hscale : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x := by
    have h : (fun y : SpaceTime 3 => S.scale y) =
        fun y => S.a ^ 2 * ((S.conformal y) ^ 2)⁻¹ := rfl
    rw [h]
    exact ContDiffAt.mul contDiffAt_const ((hD2).inv hD2ne)
  have haxial : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x := by
    have h : (fun y : SpaceTime 3 => S.axialScale y) =
        fun y => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2 * ((S.conformal y) ^ 2)⁻¹ := rfl
    rw [h]
    exact ContDiffAt.mul (ContDiffAt.mul contDiffAt_const (hsinh.pow 2)) (hD2.inv hD2ne)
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

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
