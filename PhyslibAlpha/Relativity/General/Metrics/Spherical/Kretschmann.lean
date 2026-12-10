/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RicciCurv
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RiemannCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Kretschmann scalar of the static spherical chart

The fully contracted square of the Riemann tensor of a static spherical metric, prepared for
evaluation.

## i. Overview

Contracting the covariant Riemann components against their raised copy gives the Kretschmann scalar
`K = R_{ρσμν} R^{ρσμν}`, the curvature invariant used to tell genuine curvature from a coordinate
effect. `CoordinateMetric.kretschmann` writes it as an outer sum over the four covariant indices
and an inner sum over the four inverse-metric slots.

For a static spherical metric both divergences collapse. Section A lowers the mixed Riemann
components once, using that the metric is diagonal, so that the covariant component is
`g_{ρρ} R^ρ_{σμν}`. Section B collapses the inner sum: the inverse metric is diagonal, so it keeps
exactly one term and the scalar becomes a single sum over the four covariant indices whose summand
is a diagonal weight times the square of a component.

Section C evaluates that sum for an arbitrary profile: with the covariant components of the chart in
hand, `K` is a polynomial in `f`, `f'` and `f''`, namely `f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`.

## ii. Key results

- `Metrics.Spherical.kretschmann` : the Kretschmann scalar `K = R_{ρσμν} R^{ρσμν}` of the chart.
- `Metrics.Spherical.covariantRiemann_apply` : `R_{ρσμν} = g_{ρρ} R^ρ_{σμν}`, the lowering of the
  first index for a diagonal metric.
- `Metrics.Spherical.sum_ginvComp_mul_covariantRiemann` : the contraction against four
  inverse-metric slots keeps only the diagonal term.
- `Metrics.Spherical.kretschmann_eq` : the scalar as
  `∑ ρ σ μ ν, g^{ρρ} g^{σσ} g^{μμ} g^{νν} R_{ρσμν}²`.
- `Metrics.Spherical.kretschmann_value` : the value `f''² + 4 f'²/r² + 4 (1 - f)²/r⁴` of the scalar
  in terms of the profile and its first two derivatives.

## iii. Table of contents

- A. Lowering the first index
- B. The Kretschmann scalar in terms of the covariant components
- C. The value of the scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13 (Sec. 13.5).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spherical

/-!

## A. Lowering the first index

The covariant component is a sum over the metric against the mixed components, and a diagonal
metric keeps the single slot whose index matches.

-/

/-- For a diagonal metric the covariant Riemann component is `g_{ρρ} R^ρ_{σμν}`: the lowering sum
keeps only the slot whose index matches the first index. -/
lemma covariantRiemann_apply (S : StaticSphericalMetric) (x : SpaceTime 3)
    (ρ σ μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).covariantRiemannComp x ρ σ μ ν =
      gComp S x ρ ρ * (toCoordinateMetric S).riemannComp x ρ σ μ ν := by
  rw [CoordinateMetric.covariantRiemannComp_formula]
  simp only [toCoordinateMetric_gComp]
  rw [Finset.sum_eq_single ρ]
  · intro b _ hb
    rw [gComp_off S x (Ne.symm hb)]
    simp
  · intro h
    exact absurd (Finset.mem_univ ρ) h

/-!

## B. The Kretschmann scalar in terms of the covariant components

Each of the four inverse-metric slots selects the index it is contracted with, one slot at a time,
so the raised copy collapses to the diagonal weight times the covariant component.

-/

/-- The Kretschmann scalar of the chart: the fully contracted square of the covariant Riemann
tensor, `K = R_{ρσμν} R^{ρσμν}`, where the raised copy is taken with the inverse metric. -/
noncomputable def kretschmann (S : StaticSphericalMetric) (x : SpaceTime 3) : ℝ :=
  CoordinateMetric.kretschmann (toCoordinateMetric S) x

/-- Contracting the covariant Riemann components against four inverse-metric slots keeps only the
diagonal: every slot is evaluated at its own index. -/
lemma sum_ginvComp_mul_covariantRiemann (S : StaticSphericalMetric) (x : SpaceTime 3)
    (a b c d : Fin 1 ⊕ Fin 3) :
    (∑ α : Fin 1 ⊕ Fin 3, ∑ β : Fin 1 ⊕ Fin 3, ∑ γ : Fin 1 ⊕ Fin 3,
        ∑ δ : Fin 1 ⊕ Fin 3,
          ginvComp S x a α * ginvComp S x b β * ginvComp S x c γ * ginvComp S x d δ *
            (toCoordinateMetric S).covariantRiemannComp x α β γ δ) =
      ginvComp S x a a * ginvComp S x b b * ginvComp S x c c * ginvComp S x d d *
        (toCoordinateMetric S).covariantRiemannComp x a b c d := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single d]
        · intro e _ he
          rw [ginvComp_off S x he.symm]
          simp
        · intro h
          exact absurd (Finset.mem_univ d) h
      · intro e _ he
        rw [ginvComp_off S x he.symm]
        simp
      · intro h
        exact absurd (Finset.mem_univ c) h
    · intro e _ he
      rw [ginvComp_off S x he.symm]
      simp
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro e _ he
    rw [ginvComp_off S x he.symm]
    simp
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The Kretschmann scalar of the chart as a single sum over the four covariant indices: the
diagonal inverse metric collapses the raised copy, so each covariant component appears squared and
weighted by the four diagonal entries of the inverse metric at its indices. -/
lemma kretschmann_eq (S : StaticSphericalMetric) (x : SpaceTime 3) :
    kretschmann S x =
      ∑ ρ : Fin 1 ⊕ Fin 3, ∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3,
        ∑ ν : Fin 1 ⊕ Fin 3,
          ginvComp S x ρ ρ * ginvComp S x σ σ * ginvComp S x μ μ * ginvComp S x ν ν *
            (toCoordinateMetric S).covariantRiemannComp x ρ σ μ ν ^ 2 := by
  rw [kretschmann, CoordinateMetric.kretschmann_def]
  simp only [toCoordinateMetric_ginvComp]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [sum_ginvComp_mul_covariantRiemann]
  ring

/-!

## C. The value of the scalar

The sum is evaluated once and for all by feeding it the covariant components of section A: every one
of the 256 index quadruples contributes either nothing or a square of a component that the chart
already tabulates, and what is left is the rational expression in the profile and its first two
derivatives.

-/

-- The 256 components are listed uniformly below, but a component whose weight vanishes never
-- fires as a rewrite, so the unused-argument linter is switched off for this single declaration.
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- The Kretschmann scalar of the static spherical chart as a function of the profile and its first
two derivatives: `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`. -/
theorem kretschmann_value (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    kretschmann S x =
      (deriv (deriv S.metricFn) (radius x)) ^ 2 +
        4 * (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 +
          4 * (1 - S.metricFn (radius x)) ^ 2 / (radius x) ^ 4 := by
  rw [kretschmann_eq]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    covariantRiemann_apply]
  have h_tttt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tttr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
        (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tttth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tttph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttrt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
        (by intro y; simp [christoffel]) (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0))
        (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttrr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
        (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttrth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
        (by intro y; simp [christoffel]) (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0))
        (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttrph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
        (by intro y; simp [christoffel]) (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0))
        (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tttht :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttthr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
        (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 1),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttthth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttthph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttpht :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttphr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
        (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 2),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttphth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ttphph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trtt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
        (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trtr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 0) = _ :=
    riemann_ttrtr S x hx hcont hd hf hf0 hf'
  have h_trtth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
        (by intro y; simp [christoffel]) (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0))
        (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trtph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
        (by intro y; simp [christoffel]) (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0))
        (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trrt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) =
        -(toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) :=
    CoordinateMetric.riemannComp_skew_last (toCoordinateMetric S) x
      (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)
  have h_trrt_base :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) = _ :=
    riemann_ttrtr S x hx hcont hd hf hf0 hf'
  rw [h_trrt, h_trrt_base]
  have h_trrr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trrth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trrph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trtht :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
        (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 1),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trthr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trthth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trthph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trpht :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
        (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 2),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trphr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trphth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_trphph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthtt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthtr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthtth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 1) = _ :=
    riemann_tthetathetat S x hx hcont hd hf hf0
  have h_tthtph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthrt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthrr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthrth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthrph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tththt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inl 0) = _ :=
    riemann_tthetathetat_swap S x hx hcont hd hf hf0
  have h_tththr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tththth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tththph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthpht :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthphr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthphth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tthphph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphtt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphtr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphtth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphtph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 2) = _ :=
    riemann_tphitphit S x hx hcont hd hf hf0
  have h_tphrt :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphrr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphrth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphrph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphtht :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphthr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphthth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphthph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphpht :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inl 0) = _ :=
    riemann_tphitphit_swap S x hx hcont hd hf hf0
  have h_tphphr :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphphth :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_tphphph :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rttt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)
        (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (by intro y; simp [christoffel])
        ((hf.mul hf').div_const 2) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rttr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 0) = _ :=
    riemann_rttr S x hx hcont hd hf hf0 hf'
  have h_rttth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
        (by intro y; simp [christoffel]) ((hf.mul hf').div_const 2) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rttph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
        (by intro y; simp [christoffel]) ((hf.mul hf').div_const 2) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
        -(toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) :=
    CoordinateMetric.riemannComp_skew_last (toCoordinateMetric S) x
      (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
  have h_rtrt_base :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) = _ :=
    riemann_rttr S x hx hcont hd hf hf0 hf'
  rw [h_rtrt, h_rtrt_base]
  have h_rtrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rttht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)
        (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (by intro y; simp [christoffel])
        ((hf.mul hf').div_const 2) (Sum.inr 1), deriv_christoffel_of_zero S x hx hcont hd
        (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)
        (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (by intro y; simp [christoffel])
        ((hf.mul hf').div_const 2) (Sum.inr 2), deriv_christoffel_of_zero S x hx hcont hd
        (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rtphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrtht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 1),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (by intro y; simp [christoffel])
        (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 2),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rrphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
        (fun s : ℝ => -(s * S.metricFn s)) (by intro y; simp [christoffel])
        ((differentiableAt_id.mul hf).neg) (Sum.inl 0), deriv_christoffel_of_zero S x hx hcont hd
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
        -(toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) :=
    CoordinateMetric.riemannComp_skew_last (toCoordinateMetric S) x
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
  have h_rthrth_base :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) = _ :=
    riemann_rthetathetar S x hx hcont hd hf hf0
  rw [h_rthrth, h_rthrth_base]
  have h_rthrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rththt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (fun s : ℝ => -(s * S.metricFn s))
        (by intro y; simp [christoffel]) ((differentiableAt_id.mul hf).neg) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rththr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 0) = _ :=
    riemann_rthetathetar S x hx hcont hd hf hf0
  have h_rththth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
        (fun s : ℝ => -(s * S.metricFn s)) (by intro y; simp [christoffel])
        ((differentiableAt_id.mul hf).neg) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rththph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (fun s : ℝ => -(s * S.metricFn s))
        (by intro y; simp [christoffel]) ((differentiableAt_id.mul hf).neg) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
        (fun s : ℝ => -(s * S.metricFn s)) (by intro y; simp [christoffel])
        ((differentiableAt_id.mul hf).neg) (Sum.inr 2), deriv_christoffel_of_zero S x hx hcont hd
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rthphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_rphiphi S x hx hcont hf (Sum.inl 0), deriv_christoffel_of_zero S x hx
        hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
        -(toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) :=
    CoordinateMetric.riemannComp_skew_last (toCoordinateMetric S) x
      (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
  have h_rphrph_base :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) = _ :=
    riemann_rphiphiphir S x hx hcont hd hf hf0
  rw [h_rphrph, h_rphrph_base]
  have h_rphtht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_rphiphi S x hx hcont hf (Sum.inr 1), deriv_christoffel_of_zero S x hx
        hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_rphpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_rphiphi S x hx hcont hf (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_rphphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 0) = _ :=
    riemann_rphiphiphir S x hx hcont hd hf hf0
  have h_rphphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_rphiphi S x hx hcont hf (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_rphphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_rphiphi S x hx hcont hf (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thttt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thttr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thttth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 1) = _ :=
    riemann_thetathetat S x hx hcont hd hf hf0
  have h_thttph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thttht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
        -(toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) :=
    CoordinateMetric.riemannComp_skew_last (toCoordinateMetric S) x
      (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
  have h_thttht_base :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) = _ :=
    riemann_thetathetat S x hx hcont hd hf hf0
  rw [h_thttht, h_thttht_base]
  have h_thtthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thtphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) = _ :=
    riemann_thetar_thetar_swap S x hx hcont hd hf hf0
  have h_thrrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrtht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 0) = _ :=
    riemann_thetar_thetar S x hx hcont hd hf hf0
  have h_thrthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 2),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thrphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thththt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thththr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 1),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thththth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thththph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 2),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_ththphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)
        (fun s : ℝ => -(Real.sin s * Real.cos s)) (by intro y; simp [christoffel])
        ((Real.differentiableAt_sin.mul Real.differentiableAt_cos).neg) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)
        (fun s : ℝ => -(Real.sin s * Real.cos s)) (by intro y; simp [christoffel])
        ((Real.differentiableAt_sin.mul Real.differentiableAt_cos).neg) (Sum.inr 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_thphtht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) = _ :=
    riemann_thetaphiphitheta S x hx hcont hd hf hf0
  have h_thphpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 2) (fun s : ℝ => -(Real.sin s * Real.cos s))
        (by intro y; simp [christoffel])
        ((Real.differentiableAt_sin.mul Real.differentiableAt_cos).neg) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_thphphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 2) (fun s : ℝ => -(Real.sin s * Real.cos s))
        (by intro y; simp [christoffel])
        ((Real.differentiableAt_sin.mul Real.differentiableAt_cos).neg) (Sum.inr 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_thphphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 1) = _ :=
    riemann_thetaphi_phitheta S x hx hcont hd hf hf0
  have h_thphphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)
        (fun s : ℝ => -(Real.sin s * Real.cos s)) (by intro y; simp [christoffel])
        ((Real.differentiableAt_sin.mul Real.differentiableAt_cos).neg) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phttt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phttr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phttth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phttph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 2) = _ :=
    riemann_phiphit S x hx hcont hd hf hf0
  have h_phtrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phttht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
        -(toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) :=
    CoordinateMetric.riemannComp_skew_last (toCoordinateMetric S) x
      (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0)
  have h_phtpht_base :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) = _ :=
    riemann_phiphit S x hx hcont hd hf hf0
  rw [h_phtpht, h_phtpht_base]
  have h_phtphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phtphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) = _ :=
    riemann_phir_phir_swap S x hx hcont hd hf hf0
  have h_phrtht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 1),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 0) = _ :=
    riemann_phir_phir S x hx hcont hd hf hf0
  have h_phrphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phrphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_phththt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phththr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phththth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phththph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) = _ :=
    riemann_phitheta_phitheta_swap S x hx hcont hd hf hf0
  have h_phthpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 1) (fun s : ℝ => Real.cos s / Real.sin s)
        (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phthphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 1) (fun s : ℝ => Real.cos s / Real.sin s)
        (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_phthphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 1) = _ :=
    riemann_phitheta_phitheta S x hx hcont hd hf hf0
  have h_phthphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphtt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphtr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphtth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inl 0),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphtph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphrt :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphrr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphrth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 0),
        deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_phphrph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphtht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 1) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) (fun s : ℝ => Real.cos s / Real.sin s)
        (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inl 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphthr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 1),
        deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 0)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring

  have h_phphthth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphthph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) (fun s : ℝ => Real.cos s / Real.sin s)
        (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphpht :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 2) (Sum.inl 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphphr :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 0) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
        (fun s : ℝ => 1 / s) (by intro y; simp [christoffel])
        (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 2),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphphth :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_comp_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)
        (fun s : ℝ => Real.cos s / Real.sin s) (by intro y; simp [christoffel])
        (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 2),
        deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  have h_phphphph :
      (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 2)
        (Sum.inr 2) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 2)
        (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]

  simp only [h_tttt, h_tttr, h_tttth, h_tttph, h_ttrt, h_ttrr, h_ttrth, h_ttrph]
  simp only [h_tttht, h_ttthr, h_ttthth, h_ttthph, h_ttpht, h_ttphr, h_ttphth, h_ttphph]
  simp only [h_trtt, h_trtr, h_trtth, h_trtph, h_trrt, h_trrr, h_trrth, h_trrph]
  simp only [h_trtht, h_trthr, h_trthth, h_trthph, h_trpht, h_trphr, h_trphth, h_trphph]
  simp only [h_tthtt, h_tthtr, h_tthtth, h_tthtph, h_tthrt, h_tthrr, h_tthrth, h_tthrph]
  simp only [h_tththt, h_tththr, h_tththth, h_tththph, h_tthpht, h_tthphr, h_tthphth, h_tthphph]
  simp only [h_tphtt, h_tphtr, h_tphtth, h_tphtph, h_tphrt, h_tphrr, h_tphrth, h_tphrph]
  simp only [h_tphtht, h_tphthr, h_tphthth, h_tphthph, h_tphpht, h_tphphr, h_tphphth, h_tphphph]
  simp only [h_rttt, h_rttr, h_rttth, h_rttph, h_rtrt, h_rtrr, h_rtrth, h_rtrph]
  simp only [h_rttht, h_rtthr, h_rtthth, h_rtthph, h_rtpht, h_rtphr, h_rtphth, h_rtphph]
  simp only [h_rrtt, h_rrtr, h_rrtth, h_rrtph, h_rrrt, h_rrrr, h_rrrth, h_rrrph]
  simp only [h_rrtht, h_rrthr, h_rrthth, h_rrthph, h_rrpht, h_rrphr, h_rrphth, h_rrphph]
  simp only [h_rthtt, h_rthtr, h_rthtth, h_rthtph, h_rthrt, h_rthrr, h_rthrth, h_rthrph]
  simp only [h_rththt, h_rththr, h_rththth, h_rththph, h_rthpht, h_rthphr, h_rthphth, h_rthphph]
  simp only [h_rphtt, h_rphtr, h_rphtth, h_rphtph, h_rphrt, h_rphrr, h_rphrth, h_rphrph]
  simp only [h_rphtht, h_rphthr, h_rphthth, h_rphthph, h_rphpht, h_rphphr, h_rphphth, h_rphphph]
  simp only [h_thttt, h_thttr, h_thttth, h_thttph, h_thtrt, h_thtrr, h_thtrth, h_thtrph]
  simp only [h_thttht, h_thtthr, h_thtthth, h_thtthph, h_thtpht, h_thtphr, h_thtphth, h_thtphph]
  simp only [h_thrtt, h_thrtr, h_thrtth, h_thrtph, h_thrrt, h_thrrr, h_thrrth, h_thrrph]
  simp only [h_thrtht, h_thrthr, h_thrthth, h_thrthph, h_thrpht, h_thrphr, h_thrphth, h_thrphph]
  simp only [h_ththtt, h_ththtr, h_ththtth, h_ththtph, h_ththrt, h_ththrr, h_ththrth, h_ththrph]
  simp only
    [h_thththt, h_thththr, h_thththth, h_thththph, h_ththpht, h_ththphr, h_ththphth, h_ththphph]
  simp only [h_thphtt, h_thphtr, h_thphtth, h_thphtph, h_thphrt, h_thphrr, h_thphrth, h_thphrph]
  simp only
    [h_thphtht, h_thphthr, h_thphthth, h_thphthph, h_thphpht, h_thphphr, h_thphphth, h_thphphph]
  simp only [h_phttt, h_phttr, h_phttth, h_phttph, h_phtrt, h_phtrr, h_phtrth, h_phtrph]
  simp only [h_phttht, h_phtthr, h_phtthth, h_phtthph, h_phtpht, h_phtphr, h_phtphth, h_phtphph]
  simp only [h_phrtt, h_phrtr, h_phrtth, h_phrtph, h_phrrt, h_phrrr, h_phrrth, h_phrrph]
  simp only [h_phrtht, h_phrthr, h_phrthth, h_phrthph, h_phrpht, h_phrphr, h_phrphth, h_phrphph]
  simp only [h_phthtt, h_phthtr, h_phthtth, h_phthtph, h_phthrt, h_phthrr, h_phthrth, h_phthrph]
  simp only
    [h_phththt, h_phththr, h_phththth, h_phththph, h_phthpht, h_phthphr, h_phthphth, h_phthphph]
  simp only [h_phphtt, h_phphtr, h_phphtth, h_phphtph, h_phphrt, h_phphrr, h_phphrth, h_phphrph]
  simp only
    [h_phphtht, h_phphthr, h_phphthth, h_phphthph, h_phphpht, h_phphphr, h_phphphth, h_phphphph]
  simp only [ginvComp_tt, ginvComp_rr, ginvComp_thetatheta, ginvComp_phiphi, gComp_tt,
    gComp_rr, gComp_thetatheta, gComp_phiphi, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_mul, mul_eq_zero, add_zero, zero_add, pow_two]
  rw [deriv_metricFn_mul_derivFn_div_two S.metricFn (radius x) hf hf']
  field_simp [hx.1, hx.2.2, hf0]
  ring

end Metrics.Spherical

end GeneralRelativity
