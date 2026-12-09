/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Tables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Derivatives of the toroidal Christoffel symbols

The partial derivatives `∂_ξ Γ^k_{ij}` that the toroidal Riemann components contain.

## i. Overview

The Riemann tensor is built from the connection and its coordinate derivatives, so the curvature of
a static toroidal spacetime needs `∂_μ Γ^k_{ij}`. A symbol is replaced on a neighbourhood by its
closed-form table entry (`eventual_christoffel_eq`), and the toroidal radial coordinate
`ξ = x (Sum.inr 0)` then lets the spacetime derivative be read off from the ordinary derivative of
the profile through `SpaceTime.deriv_comp_coord`.

Only the two symbols whose profile is a function of `ξ` alone, `Γ^t_{tξ} = f'/(2f)` and
`Γ^ξ_{tt} = f f'/2`, are differentiated here: they are the ones that enter the components of
`Toroidal/RiemannCurv.lean`. The angular and axial symbols depend on both chart coordinates, so
their derivatives need a chain rule for a two-variable function of two coordinates, which this
module does not supply.

## ii. Key results

- `ToroidalMetric.deriv_christoffel_ttr` : `∂_ξ Γ^t_{tξ}` is the derivative of the profile
  `f'/(2f)`.
- `ToroidalMetric.deriv_christoffel_rtt` : `∂_ξ Γ^ξ_{tt}` is the derivative of `f f'/2`.

## iii. Table of contents

- A. The radial derivatives of `Γ^t_{tξ}` and `Γ^ξ_{tt}`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The radial derivatives of `Γ^t_{tξ}` and `Γ^ξ_{tt}`

-/

/-- The radial derivative of `Γ^t_{tξ}` is the derivative of its profile `f'/(2f)`. -/
lemma deriv_christoffel_ttr (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radialCoord x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  simp only [christoffel]
  have hf0 : S.metricFn (radialCoord x) ≠ 0 := hx.1
  have hψ : DifferentiableAt ℝ (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
      (radialCoord x) :=
    (GeneralRelativity.Metrics.hasDerivAt_derivFn_div_two_mul S.metricFn (radialCoord x)
      hf hf' hf0).differentiableAt
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
    (deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radialCoord x))
    (Sum.inr 0) x hψ.hasDerivAt (Sum.inr 0)
  simpa [radialCoord] using h

/-- The radial derivative of `Γ^ξ_{tt}` is the derivative of its profile `f f'/2`. -/
lemma deriv_christoffel_rtt (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radialCoord x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  simp only [christoffel]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
      (radialCoord x) :=
    (GeneralRelativity.Metrics.hasDerivAt_metricFn_mul_derivFn_div_two S.metricFn
      (radialCoord x) hf hf').differentiableAt
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
    (deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radialCoord x))
    (Sum.inr 0) x hψ.hasDerivAt (Sum.inr 0)
  simpa [radialCoord] using h

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
