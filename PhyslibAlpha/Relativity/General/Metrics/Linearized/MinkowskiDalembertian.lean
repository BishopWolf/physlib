/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.Laplacian3
public import PhyslibAlpha.Mathematics.Calculus.CoordDeriv

/-!

# Minkowski d'Alembertian wave operator

The flat-space d'Alembertian `□_η f = η^{μν} ∂_μ ∂_ν f` on four-dimensional Minkowski spacetime.

## i. Overview

In `(-, +, +, +)` signature, the flat-space wave operator is defined by
`minkowskiDalembertian f x = -∂_0² f + ∂_1² f + ∂_2² f + ∂_3² f`.
It governs both gravitational radiation in Lorenz gauge and scalar wave equations on Minkowski
spacetime, and reduces on static fields (`∂_0 Φ = 0`) to `laplacian3`.

## ii. Key results

- `minkowskiDalembertian` : Minkowski d'Alembertian wave operator `□_η`.
- `minkowskiDalembertian_zero`, `minkowskiDalembertian_const_mul`, `minkowskiDalembertian_neg`,
  `minkowskiDalembertian_add` : vanishing on zero and linearity.
- `minkowskiDalembertian_eq_laplacian3_of_static` : static reduction `□_η Φ = ∇² Φ`.

## iii. Table of contents

- A. The Minkowski d'Alembertian `□_η`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18 & Ch. 35.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=150). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

namespace Metrics.Linearized

open CoordinateCurvature

/-!

## A. The Minkowski d'Alembertian `□_η`

The flat-space hyperbolic wave operator `-∂_t² + ∇²` obtained by contracting second coordinate
derivatives with the Minkowski metric.

-/

/-- Minkowski d'Alembertian (wave operator) `□f = -∂_0² f + ∂_1² f + ∂_2² f + ∂_3² f`. -/
noncomputable def minkowskiDalembertian (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  - CoordinateCurvature.coordDeriv 0 (CoordinateCurvature.coordDeriv 0 f) x +
    CoordinateCurvature.coordDeriv 1 (CoordinateCurvature.coordDeriv 1 f) x +
    CoordinateCurvature.coordDeriv 2 (CoordinateCurvature.coordDeriv 2 f) x +
    CoordinateCurvature.coordDeriv 3 (CoordinateCurvature.coordDeriv 3 f) x

/-- Applying `minkowskiDalembertian` to the identically zero scalar function yields `0`. -/
lemma minkowskiDalembertian_zero (x : Fin 4 → ℝ) :
    minkowskiDalembertian (fun _ : Fin 4 → ℝ => (0 : ℝ)) x = 0 := by
  have hpd : ∀ μ : Fin 4, CoordinateCurvature.coordDeriv μ (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 :=
    fun μ => funext fun y => CoordinateCurvature.coordDeriv_const μ 0 y
  simp only [minkowskiDalembertian, hpd, CoordinateCurvature.coordDeriv_const]
  norm_num

/-- Scaling linearity of the Minkowski d'Alembertian: `□_η (c f) = c □_η f`. -/
lemma minkowskiDalembertian_const_mul (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    minkowskiDalembertian (fun y => c * f y) x = c * minkowskiDalembertian f x := by
  have h0 : CoordinateCurvature.coordDeriv 0 (fun y => c * f y) = fun y => c * CoordinateCurvature.coordDeriv 0 f y :=
    funext fun y => CoordinateCurvature.coordDeriv_const_mul 0 c y
  have h1 : CoordinateCurvature.coordDeriv 1 (fun y => c * f y) = fun y => c * CoordinateCurvature.coordDeriv 1 f y :=
    funext fun y => CoordinateCurvature.coordDeriv_const_mul 1 c y
  have h2 : CoordinateCurvature.coordDeriv 2 (fun y => c * f y) = fun y => c * CoordinateCurvature.coordDeriv 2 f y :=
    funext fun y => CoordinateCurvature.coordDeriv_const_mul 2 c y
  have h3 : CoordinateCurvature.coordDeriv 3 (fun y => c * f y) = fun y => c * CoordinateCurvature.coordDeriv 3 f y :=
    funext fun y => CoordinateCurvature.coordDeriv_const_mul 3 c y
  simp only [minkowskiDalembertian, h0, h1, h2, h3, CoordinateCurvature.coordDeriv_const_mul]
  ring

/-- Sign linearity of the Minkowski d'Alembertian: `□_η (-f) = -□_η f`. -/
lemma minkowskiDalembertian_neg (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    minkowskiDalembertian (fun y => -f y) x = -minkowskiDalembertian f x := by
  have hfun : (fun y => -f y) = fun y => (-1 : ℝ) * f y := funext fun y => by ring
  rw [hfun, minkowskiDalembertian_const_mul]
  ring

/-- Additivity of the Minkowski d'Alembertian on `C²` scalar fields `f` and `g` at `x`. -/
lemma minkowskiDalembertian_add (f g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    minkowskiDalembertian (fun y => f y + g y) x =
      minkowskiDalembertian f x + minkowskiDalembertian g x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hg_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hterm0 :
      CoordinateCurvature.coordDeriv 0 (CoordinateCurvature.coordDeriv 0 fun y => f y + g y) x =
        CoordinateCurvature.coordDeriv 0 (CoordinateCurvature.coordDeriv 0 f) x +
          CoordinateCurvature.coordDeriv 0 (CoordinateCurvature.coordDeriv 0 g) x := by
    have hcongr : CoordinateCurvature.coordDeriv 0 (fun y => f y + g y) =ᶠ[nhds x]
        fun y => CoordinateCurvature.coordDeriv 0 f y + CoordinateCurvature.coordDeriv 0 g y := by
      filter_upwards [hf_nhds, hg_nhds] with y hyf hyg
      exact CoordinateCurvature.coordDeriv_add 0 y (slice_differentiableAt 0 (hyf.differentiableAt (by norm_num)))
        (slice_differentiableAt 0 (hyg.differentiableAt (by norm_num)))
    rw [CoordinateCurvature.coordDeriv_congr_nhds 0 x hcongr,
      CoordinateCurvature.coordDeriv_add 0 x (slice_differentiableAt 0
          (CoordinateCurvature.coordDeriv_differentiableAt 0 hf))
        (slice_differentiableAt 0 (CoordinateCurvature.coordDeriv_differentiableAt 0 hg))]
  -- repeat for spatial indices 1,2,3
  have hterm1 :
      CoordinateCurvature.coordDeriv 1 (CoordinateCurvature.coordDeriv 1 fun y => f y + g y) x =
        CoordinateCurvature.coordDeriv 1 (CoordinateCurvature.coordDeriv 1 f) x +
          CoordinateCurvature.coordDeriv 1 (CoordinateCurvature.coordDeriv 1 g) x := by
    have hcongr : CoordinateCurvature.coordDeriv 1 (fun y => f y + g y) =ᶠ[nhds x]
        fun y => CoordinateCurvature.coordDeriv 1 f y + CoordinateCurvature.coordDeriv 1 g y := by
      filter_upwards [hf_nhds, hg_nhds] with y hyf hyg
      exact CoordinateCurvature.coordDeriv_add 1 y (slice_differentiableAt 1 (hyf.differentiableAt (by norm_num)))
        (slice_differentiableAt 1 (hyg.differentiableAt (by norm_num)))
    rw [CoordinateCurvature.coordDeriv_congr_nhds 1 x hcongr,
      CoordinateCurvature.coordDeriv_add 1 x (slice_differentiableAt 1
          (CoordinateCurvature.coordDeriv_differentiableAt 1 hf))
        (slice_differentiableAt 1 (CoordinateCurvature.coordDeriv_differentiableAt 1 hg))]
  have hterm2 :
      CoordinateCurvature.coordDeriv 2 (CoordinateCurvature.coordDeriv 2 fun y => f y + g y) x =
        CoordinateCurvature.coordDeriv 2 (CoordinateCurvature.coordDeriv 2 f) x +
          CoordinateCurvature.coordDeriv 2 (CoordinateCurvature.coordDeriv 2 g) x := by
    have hcongr : CoordinateCurvature.coordDeriv 2 (fun y => f y + g y) =ᶠ[nhds x]
        fun y => CoordinateCurvature.coordDeriv 2 f y + CoordinateCurvature.coordDeriv 2 g y := by
      filter_upwards [hf_nhds, hg_nhds] with y hyf hyg
      exact CoordinateCurvature.coordDeriv_add 2 y (slice_differentiableAt 2 (hyf.differentiableAt (by norm_num)))
        (slice_differentiableAt 2 (hyg.differentiableAt (by norm_num)))
    rw [CoordinateCurvature.coordDeriv_congr_nhds 2 x hcongr,
      CoordinateCurvature.coordDeriv_add 2 x (slice_differentiableAt 2
          (CoordinateCurvature.coordDeriv_differentiableAt 2 hf))
        (slice_differentiableAt 2 (CoordinateCurvature.coordDeriv_differentiableAt 2 hg))]
  have hterm3 :
      CoordinateCurvature.coordDeriv 3 (CoordinateCurvature.coordDeriv 3 fun y => f y + g y) x =
        CoordinateCurvature.coordDeriv 3 (CoordinateCurvature.coordDeriv 3 f) x +
          CoordinateCurvature.coordDeriv 3 (CoordinateCurvature.coordDeriv 3 g) x := by
    have hcongr : CoordinateCurvature.coordDeriv 3 (fun y => f y + g y) =ᶠ[nhds x]
        fun y => CoordinateCurvature.coordDeriv 3 f y + CoordinateCurvature.coordDeriv 3 g y := by
      filter_upwards [hf_nhds, hg_nhds] with y hyf hyg
      exact CoordinateCurvature.coordDeriv_add 3 y (slice_differentiableAt 3 (hyf.differentiableAt (by norm_num)))
        (slice_differentiableAt 3 (hyg.differentiableAt (by norm_num)))
    rw [CoordinateCurvature.coordDeriv_congr_nhds 3 x hcongr,
      CoordinateCurvature.coordDeriv_add 3 x (slice_differentiableAt 3
          (CoordinateCurvature.coordDeriv_differentiableAt 3 hf))
        (slice_differentiableAt 3 (CoordinateCurvature.coordDeriv_differentiableAt 3 hg))]
  simp only [minkowskiDalembertian, hterm0, hterm1, hterm2, hterm3]
  ring

/-- For a static scalar field (`∂_0 Φ = 0`), the Minkowski d'Alembertian reduces to `laplacian3`. -/
lemma minkowskiDalembertian_eq_laplacian3_of_static (Φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hstat : ∀ y, CoordinateCurvature.coordDeriv 0 Φ y = 0) :
    minkowskiDalembertian Φ x = laplacian3 Φ x := by
  have h0fun : CoordinateCurvature.coordDeriv 0 Φ = fun _ => 0 := funext hstat
  have h0deriv : CoordinateCurvature.coordDeriv 0 (CoordinateCurvature.coordDeriv 0 Φ) x = 0 := by
    simp [h0fun, CoordinateCurvature.coordDeriv_const]
  simp [minkowskiDalembertian, laplacian3, h0deriv]

end Metrics.Linearized

end GeneralRelativity