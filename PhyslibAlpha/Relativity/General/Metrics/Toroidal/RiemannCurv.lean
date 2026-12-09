/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.ChristoffelDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Riemann curvature of the static toroidal metric

The Riemann components of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²D⁻² dη² + a² sinh²ξ D⁻² dφ²` with
`D = cosh ξ - cos η` that carry exactly one time index, in closed form.

## i. Overview

The coordinate Riemann tensor is
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`, so each
component combines two derivatives of the connection with a contraction of connection products. The
computed symbols are replaced by the closed-form table (`christoffel_eq`), and the one derivative
term that does not vanish is read off from `Toroidal/ChristoffelDeriv.lean`.

The chart is static, so the connection has no time derivatives and every symbol with a lower time
index and an upper angular index vanishes. That leaves:

* `R^t_{ξtξ} = -f''/(2f)` and `R^ξ_{tξt} = f f''/2`, the pair the chart shares with every static
  diagonal metric;
* `R^η_{tηt} = -f f' sinh ξ/(2D)` and `R^φ_{tφt} = f f'(1 - cosh ξ cos η)/(2 sinh ξ D)`, the pieces
  `-Γ^η_{ηξ} Γ^ξ_{tt}` and `-Γ^φ_{φξ} Γ^ξ_{tt}` of the diagonal formula;
* `R^t_{ηtη} = a² f' sinh ξ/(2D³)` and `R^t_{φtφ} = -a² f' sinh ξ(1 - cosh ξ cos η)/(2D³)`, the
  pieces `Γ^t_{tξ} Γ^ξ_{ηη}` and `Γ^t_{tξ} Γ^ξ_{φφ}`.

Together they are the mixed components with one time index whose symbol derivatives are either zero
or, for `Γ^t_{tξ}` and `Γ^ξ_{tt}`, derivatives of a profile in `ξ` alone. The components with two
spatial curvature indices are not treated here: they need the derivative of a symbol that depends on
both chart coordinates, for which no chain rule is available in `SpaceTime.Derivatives`.

## ii. Key results

- `ToroidalMetric.riemann_ttrtr` : `R^t_{ξtξ} = -f''/(2f)`.
- `ToroidalMetric.riemann_rtrt` : `R^ξ_{tξt} = f f''/2`.
- `ToroidalMetric.riemann_tthetattheta` : `R^t_{ηtη} = a² f' sinh ξ/(2D³)`.
- `ToroidalMetric.riemann_thetathetat` : `R^η_{tηt} = -f f' sinh ξ/(2D)`.
- `ToroidalMetric.riemann_tphitphi` : `R^t_{φtφ} = -a² f' sinh ξ(1 - cosh ξ cos η)/(2D³)`.
- `ToroidalMetric.riemann_phiphit` : `R^φ_{tφt} = f f'(1 - cosh ξ cos η)/(2 sinh ξ D)`.

## iii. Table of contents

- A. The components `R^t_{ξtξ}` and `R^ξ_{tξt}`
- B. The components `R^t_{ηtη}` and `R^η_{tηt}`
- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The components `R^t_{ξtξ}` and `R^ξ_{tξt}`

With `ρ = t`, `σ = ξ`, `μ = t` and `ν = ξ`, the `t`-derivative of `Γ^t_{ξξ} = 0` vanishes, the
`ξ`-derivative of `Γ^t_{tξ}` is the derivative of `f'/(2f)`, and the connection products contribute
`-2 (f'/(2f))²`.

-/

/-- `R^t_{ξtξ} = -f''/(2f)` for the static toroidal metric. -/
lemma riemann_ttrtr (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (deriv S.metricFn) (radialCoord x)) / (2 * S.metricFn (radialCoord x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radialCoord x) :=
    deriv_christoffel_ttr S x hx hcont hd hf hf'
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel, Fintype.sum_sum_type]
  have hderiv : deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radialCoord x) =
      (deriv (deriv S.metricFn) (radialCoord x) * (2 * S.metricFn (radialCoord x)) -
        deriv S.metricFn (radialCoord x) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2 :=
    GeneralRelativity.Metrics.deriv_derivFn_div_two_mul S.metricFn (radialCoord x) hf hf' hx.1
  rw [hderiv]
  field_simp [hx.1]
  ring

/-- `R^ξ_{tξt} = f f''/2` for the static toroidal metric. -/
lemma riemann_rtrt (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
      S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x) / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radialCoord x) :=
    deriv_christoffel_rtt S x hx hcont hd hf hf'
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  have hderiv : deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s) (radialCoord x) =
      deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
        S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x) :=
    (hf.hasDerivAt.mul hf'.hasDerivAt).deriv
  rw [hderiv]
  field_simp [hx.1]
  ring

/-!

## B. The components `R^t_{ηtη}` and `R^η_{tηt}`

With `ρ = η`, `σ = t`, `μ = t` and `ν = η`, both derivative terms vanish and the only surviving
product is `-Γ^η_{ηξ} Γ^ξ_{tt}`.

-/

/-- `R^η_{tηt} = -f f' sinh ξ/(2D)` for the static toroidal metric. -/
lemma riemann_thetathetat (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
      -(S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
          Real.sinh (radialCoord x) /
        (2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)))) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 1) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx]

/-- `R^t_{ηtη} = a² f' sinh ξ/(2D³)` for the static toroidal metric. -/
lemma riemann_tthetattheta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) /
        (2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 1) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx]

/-!

## C. The components `R^t_{φtφ}` and `R^φ_{tφt}`

With `ρ = φ`, `σ = t`, `μ = t` and `ν = φ`, both derivative terms vanish and the only surviving
product is `-Γ^φ_{φξ} Γ^ξ_{tt}`.

-/

/-- `R^φ_{tφt} = f f'(1 - cosh ξ cos η)/(2 sinh ξ D)` for the static toroidal metric. -/
lemma riemann_phiphit (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
          (1 - Real.cosh (radialCoord x) * Real.cos (polarAngle x)) /
        (2 * Real.sinh (radialCoord x) *
          (Real.cosh (radialCoord x) - Real.cos (polarAngle x))) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 2) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [sinh_ne_zero S hx, conformal_ne_zero S hx]

/-- `R^t_{φtφ} = -a² f' sinh ξ (1 - cosh ξ cos η)/(2D³)` for the static toroidal metric. -/
lemma riemann_tphitphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      -(S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
          (1 - Real.cosh (radialCoord x) * Real.cos (polarAngle x)) /
        (2 * (Real.cosh (radialCoord x) - Real.cos (polarAngle x)) ^ 3)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 2) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx]


end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
