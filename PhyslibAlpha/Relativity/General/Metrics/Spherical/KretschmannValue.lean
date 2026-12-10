/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.KretschmannReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The value of the Kretschmann scalar of the static spherical chart

The scalar evaluated in closed form from the six nonvanishing components of the chart.

## i. Overview

The Kretschmann scalar contracts four inverse-metric slots against squares of covariant Riemann
components. In the static spherical chart a covariant component vanishes unless the two index
  pairs
agree, so of the `256` summands only the `24` orientations of the six index pairs survive. Their
values are the six the chart tabulates in `KretschmannReduction`, and the surviving sum is the
rational expression in the profile and its first two derivatives.

## ii. Key results

- `Metrics.Spherical.kretschmann_value` : `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`.

## iii. Table of contents

- A. The vanishing components with a repeated index
- B. The value of the scalar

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

## A. The vanishing components with a repeated index

-/


/-!

## B. The value of the scalar

Two parametric observations dispose of the components with a repeated index, and the fifteen
  patterns
of `KretschmannReduction` carry the remaining vanishings to every orientation. Only the
  twenty-four
components of the six index pairs survive, and the sum reduces to their squares.

-/

/-- A covariant component with a repeated first index vanishes. -/
lemma covariantRiemann_zero_repeated_first (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hdom : (toCoordinateMetric S).domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x)
    (ρ μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).covariantRiemannComp x ρ ρ μ ν = 0 := by
  have h := CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 ρ ρ μ ν
  linarith

/-- A covariant component with a repeated last index vanishes. -/
lemma covariantRiemann_zero_repeated_last (S : StaticSphericalMetric) (x : SpaceTime 3)
    (ρ σ μ : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).covariantRiemannComp x ρ σ μ μ = 0 := by
  have h := CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x ρ σ μ μ
  linarith

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- The Kretschmann scalar of the static spherical chart as a function of the profile and its
  first
two derivatives: `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`. -/
theorem kretschmann_value (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmann S x =
      (deriv (deriv S.metricFn) (radius x)) ^ 2 +
        4 * (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 +
          4 * (1 - S.metricFn (radius x)) ^ 2 / (radius x) ^ 4 := by
  have hdom : (toCoordinateMetric S).domain ∈ nhds x := by
    rw [toCoordinateMetric_domain]
    exact eventually_regular S hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmann_eq]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  have h_rep_first := covariantRiemann_zero_repeated_first S x hx hcont hd hf hf0 hdom hgC2
  have h_rep_last := covariantRiemann_zero_repeated_last S x
  have h_trtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
        deriv (deriv S.metricFn) (radius x) / 2 := by
    have hv := covariantRiemann_trtr S x hx hcont hd hf hf0 hf'
    linarith

  have h_trtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    linarith

  have h_trtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    linarith

  have h_trrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) =
        -(deriv (deriv S.metricFn) (radius x) / 2) := by
    have hv := covariantRiemann_trtr S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_trrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    linarith

  have h_trrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    linarith

  have h_trtht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_trthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_trthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    linarith

  have h_trpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_trphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_trphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tthtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_tthtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
        radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) / 2 := by
    have hv := covariantRiemann_tthetathetat S x hx hcont hd hf hf0
    linarith

  have h_tthtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    linarith

  have h_tthrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_tthrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    linarith

  have h_tthrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    linarith

  have h_tththt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) =
        -(radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) / 2) := by
    have hv := covariantRiemann_tthetathetat S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tththr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tththph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    linarith

  have h_tthpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tthphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tthphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tphtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_tphtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_tphtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
        radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) *
          Real.sin (polar x) ^ 2 / 2 := by
    have hv := covariantRiemann_tphitphit S x hx hcont hd hf hf0
    linarith

  have h_tphrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_tphrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    linarith

  have h_tphrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    linarith

  have h_tphtht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_tphthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tphthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    linarith

  have h_tphpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) =
        -(radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) *
            Real.sin (polar x) ^ 2 / 2) := by
    have hv := covariantRiemann_tphitphit S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tphphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_tphphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rttr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
        -(deriv (deriv S.metricFn) (radius x) / 2) := by
    have hv := covariantRiemann_trtr S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rttth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rttph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rtrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
        deriv (deriv S.metricFn) (radius x) / 2 := by
    have hv := covariantRiemann_trtr S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rtrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rtrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rttht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rtthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rtthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rtpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rtphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rtphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rthtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rthtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rthtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rthrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rthrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
        -(radius x * deriv S.metricFn (radius x)) / (2 * S.metricFn (radius x)) := by
    have hv := covariantRiemann_rthetar S x hx hcont hd hf hf0 hdom hgC2
    linarith

  have h_rthrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    linarith

  have h_rththt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rththr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) =
        -(-(radius x * deriv S.metricFn (radius x)) / (2 * S.metricFn (radius x))) := by
    have hv := covariantRiemann_rthetar S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rththph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    linarith

  have h_rthpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rthphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rthphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rphtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
        -(radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2) /
          (2 * S.metricFn (radius x)) := by
    have hv := covariantRiemann_rphir S x hx hcont hd hf hf0 hdom hgC2
    linarith

  have h_rphtht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    linarith

  have h_rphpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_rphphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) =
        -(-(radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2) /
            (2 * S.metricFn (radius x))) := by
    have hv := covariantRiemann_rphir S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_rphphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thttr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thttth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) =
        -(radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) / 2) := by
    have hv := covariantRiemann_tthetathetat S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thttph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thtrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thtrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thtrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thttht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
        radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) / 2 := by
    have hv := covariantRiemann_tthetathetat S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thtthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thtthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thtpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thtphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thtphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thrtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) =
        -(-(radius x * deriv S.metricFn (radius x)) / (2 * S.metricFn (radius x))) := by
    have hv := covariantRiemann_rthetar S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrtht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
        -(radius x * deriv S.metricFn (radius x)) / (2 * S.metricFn (radius x)) := by
    have hv := covariantRiemann_rthetar S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thrthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thrphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thrphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_thphtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphtht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
        radius x ^ 2 * Real.sin (polar x) ^ 2 * (1 - S.metricFn (radius x)) := by
    have hv := covariantRiemann_thetaphi S x hx hcont hd hf hf0 hdom hgC2
    linarith

  have h_thphpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_thphphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) =
        -(radius x ^ 2 * Real.sin (polar x) ^ 2 * (1 - S.metricFn (radius x))) := by
    have hv := covariantRiemann_thetaphi S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_phttr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phttth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phttph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) =
        -(radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) *
            Real.sin (polar x) ^ 2 / 2) := by
    have hv := covariantRiemann_tphitphit S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phtrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phtrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phtrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phttht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phtthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_phtthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phtpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
        radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) *
          Real.sin (polar x) ^ 2 / 2 := by
    have hv := covariantRiemann_tphitphit S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_phtphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_phtphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_phrtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) =
        -(-(radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2) /
            (2 * S.metricFn (radius x))) := by
    have hv := covariantRiemann_rphir S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrtht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrthr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrthph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phrphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
        -(radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2) /
          (2 * S.metricFn (radius x)) := by
    have hv := covariantRiemann_rphir S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_phrphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  have h_phthtr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthtth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthtph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthrt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthrth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthrph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phththt :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phththr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phththph :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) =
        -(radius x ^ 2 * Real.sin (polar x) ^ 2 * (1 - S.metricFn (radius x))) := by
    have hv := covariantRiemann_thetaphi S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthpht :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) =
        0 := by
    have hv := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthphr :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) =
        0 := by
    have hv := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_pair_symm _ hdom hgC2 _ _ _ _] at hv
    linarith

  have h_phthphth :
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
        radius x ^ 2 * Real.sin (polar x) ^ 2 * (1 - S.metricFn (radius x)) := by
    have hv := covariantRiemann_thetaphi S x hx hcont hd hf hf0 hdom hgC2
    rw [CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _] at hv
    rw [CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _] at hv
    linarith

  simp only [h_trtr, h_trtth, h_trtph, h_trrt, h_trrth, h_trrph, h_trtht, h_trthr, h_trthph,
    h_trpht, h_trphr, h_trphth, h_tthtr, h_tthtth, h_tthtph, h_tthrt, h_tthrth, h_tthrph,
    h_tththt, h_tththr, h_tththph, h_tthpht, h_tthphr, h_tthphth, h_tphtr, h_tphtth, h_tphtph,
    h_tphrt, h_tphrth, h_tphrph, h_tphtht, h_tphthr, h_tphthph, h_tphpht, h_tphphr, h_tphphth,
    h_rttr, h_rttth, h_rttph, h_rtrt, h_rtrth, h_rtrph, h_rttht, h_rtthr, h_rtthph, h_rtpht,
    h_rtphr, h_rtphth, h_rthtr, h_rthtth, h_rthtph, h_rthrt, h_rthrth, h_rthrph, h_rththt,
    h_rththr, h_rththph, h_rthpht, h_rthphr, h_rthphth, h_rphtr, h_rphtth, h_rphtph, h_rphrt,
    h_rphrth, h_rphrph, h_rphtht, h_rphthr, h_rphthph, h_rphpht, h_rphphr, h_rphphth, h_thttr,
    h_thttth, h_thttph, h_thtrt, h_thtrth, h_thtrph, h_thttht, h_thtthr, h_thtthph, h_thtpht,
    h_thtphr, h_thtphth, h_thrtr, h_thrtth, h_thrtph, h_thrrt, h_thrrth, h_thrrph, h_thrtht,
    h_thrthr, h_thrthph, h_thrpht, h_thrphr, h_thrphth, h_thphtr, h_thphtth, h_thphtph,
    h_thphrt, h_thphrth, h_thphrph, h_thphtht, h_thphthr, h_thphthph, h_thphpht, h_thphphr,
    h_thphphth, h_phttr, h_phttth, h_phttph, h_phtrt, h_phtrth, h_phtrph, h_phttht, h_phtthr,
    h_phtthph, h_phtpht, h_phtphr, h_phtphth, h_phrtr, h_phrtth, h_phrtph, h_phrrt, h_phrrth,
    h_phrrph, h_phrtht, h_phrthr, h_phrthph, h_phrpht, h_phrphr, h_phrphth, h_phthtr,
    h_phthtth, h_phthtph, h_phthrt, h_phthrth, h_phthrph, h_phththt, h_phththr, h_phththph,
    h_phthpht, h_phthphr, h_phthphth]
  simp only [h_rep_first, h_rep_last]
  simp only [ginvComp_tt, ginvComp_rr, ginvComp_thetatheta, ginvComp_phiphi, gComp_tt,
    gComp_rr, gComp_thetatheta, gComp_phiphi, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_mul, mul_eq_zero, add_zero, zero_add, pow_two]
  field_simp [hx.1, hx.2.2, hf0]
  ring

end Metrics.Spherical

end GeneralRelativity

