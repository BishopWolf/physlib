/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.LorenzGauge
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.PlaneWave
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring

/-!

# Transverse-traceless gravitational waves

Plane gravitational waves in the transverse-traceless (`TT`) gauge with `+` and `×` polarizations
and verification that they satisfy the linearized vacuum Einstein equations.

## i. Overview

A plane gravitational wave propagating along the `+z` direction with profile `f(t - z)` and
polarization amplitudes `hPlus`, `hCross` is packaged as the `MetricPerturbation`
`ttWave hPlus hCross f`. This module proves that `ttWave` is trace free, fixed by trace reversal,
automatically in Lorenz gauge for any profile `f`, and solves `linearizedEinstein = 0` for every
`C²` wave profile.

## ii. Key results

- `ttWave`, `ttWave_hComp` : transverse-traceless plane gravitational wave and its components.
- `ttWave_trace_zero`, `traceReversed_ttWave` : tracelessness and invariance under trace reversal.
- `ttWave_lorenz_gauge` : automatic Lorenz gauge for `ttWave`.
- `ttWave_linearizedEinstein_zero` : `TT` waves with `C²` profile solve `G^{(1)}_{ij} = 0`.

## iii. Table of contents

- A. Transverse-traceless gravitational waves
  - A.1. The wave and its components
  - A.2. Lorenz gauge and the linearized Einstein equations

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 35.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=155). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

/-!

## A. Transverse-traceless gravitational waves

A plane wave polarized orthogonally to its propagation direction (`+z`) automatically satisfies
both tracelessness and the Lorenz gauge condition, solving the linearized vacuum Einstein
equations.

-/

/-!

### A.1. The wave and its components

The plane-wave perturbation of `PlaneWave` is the transverse-traceless wave with profile
`f(t - z)`.

-/

/-- Transverse-traceless (`TT`) plane gravitational wave propagating along the `+z` direction
with wave profile `f(t - z)` and `+`, `×` polarization amplitudes `hPlus`, `hCross`. -/
noncomputable def ttWave (hPlus hCross : ℝ) (f : ℝ → ℝ) : MetricPerturbation 3 :=
  (PlaneWave.mk hPlus hCross f).perturbation

/-- Component formula for the transverse-traceless plane wave. -/
lemma ttWave_hComp (hPlus hCross : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3)
    (i j : Fin 1 ⊕ Fin 3) :
    (ttWave hPlus hCross f).hComp x i j =
      let w := f (x (Sum.inl 0) - x (Sum.inr 2))
      if i = Sum.inr 0 ∧ j = Sum.inr 0 then hPlus * w
      else if i = Sum.inr 1 ∧ j = Sum.inr 1 then -(hPlus * w)
      else if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
        hCross * w
      else 0 := by
  simp [ttWave, PlaneWave.perturbation, MetricPerturbation.hComp,
    CoordinateMetric.covTensorOfComp_basis_repr, PlaneWave.phase]

/-- A `TT` gravitational wave is trace-free: `η^{ij} h^{TT}_{ij} = 0`. -/
lemma ttWave_trace_zero (hPlus hCross : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3) :
    perturbationTrace (ttWave hPlus hCross f) x = 0 := by
  rw [perturbationTrace_eq_sum_diag]
  simp [ttWave_hComp, Fintype.sum_sum_type, Fin.sum_univ_three, minkowskiMatrix.inr_i_inr_i]

/-- Trace reversal acts trivially on `ttWave`. -/
lemma traceReversed_ttWave (hPlus hCross : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3)
    (i j : Fin 1 ⊕ Fin 3) :
    (ttWave hPlus hCross f).traceReversed.hComp x i j =
      (ttWave hPlus hCross f).hComp x i j := by
  rw [MetricPerturbation.hComp_traceReversed, ttWave_trace_zero]
  ring

/-- A wave profile is differentiable when its one-variable profile is. -/
private lemma differentiableAt_waveProfile (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => f (y (Sum.inl 0) - y (Sum.inr 2))) x := by
  have hlin : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => y (Sum.inl 0) - y (Sum.inr 2)) x :=
    (SpaceTime.differentiableAt_coord (Sum.inl 0) x).sub
      (SpaceTime.differentiableAt_coord (Sum.inr 2) x)
  exact hf.differentiableAt.comp x hlin

/-- A derivative of a wave profile in a spatial direction different from the propagation
direction vanishes. -/
private lemma deriv_wave_spatial_zero (c : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) (hμ0 : μ ≠ Sum.inl 0) (hμz : μ ≠ Sum.inr 2) :
    ∂_ μ (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) x = 0 := by
  let g : SpaceTime 3 → ℝ := fun y => c * f (y (Sum.inl 0) - y (Sum.inr 2))
  by_cases hdiff : DifferentiableAt ℝ g x
  · have hline : (fun t : ℝ => g (x + t • Lorentz.Vector.basis μ)) = fun _ => g x := by
      funext t
      have htime : (x + t • Lorentz.Vector.basis μ) (Sum.inl 0) = x (Sum.inl 0) := by
        simp [Lorentz.Vector.basis_apply, hμ0]
      have hz : (x + t • Lorentz.Vector.basis μ) (Sum.inr 2) = x (Sum.inr 2) := by
        simp [Lorentz.Vector.basis_apply, hμz]
      simp [g, htime, hz]
    have hpath : HasDerivAt (fun t : ℝ => x + t • Lorentz.Vector.basis μ)
        (Lorentz.Vector.basis μ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Lorentz.Vector.basis μ)).const_add x
    have hfx : HasFDerivAt g (fderiv ℝ g x)
        (x + (0 : ℝ) • Lorentz.Vector.basis μ) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => g (x + t • Lorentz.Vector.basis μ))
        (fderiv ℝ g x (Lorentz.Vector.basis μ)) 0 := by
      have h := hfx.comp_hasDerivAt 0 hpath
      simpa only [Function.comp_def] using h
    have hconst : HasDerivAt (fun t : ℝ => g (x + t • Lorentz.Vector.basis μ)) 0 0 := by
      rw [hline]
      exact hasDerivAt_const (0 : ℝ) (g x)
    have hzero : fderiv ℝ g x (Lorentz.Vector.basis μ) = 0 := hcomp.unique hconst
    rw [SpaceTime.deriv_eq, hzero]
  · rw [SpaceTime.deriv_eq, fderiv_zero_of_not_differentiableAt hdiff]
    simp

/-- The derivative of a wave profile along the time direction. -/
private lemma deriv_wave_time (c : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (x : SpaceTime 3) :
    ∂_ (Sum.inl 0) (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) x =
      c * deriv f (x (Sum.inl 0) - x (Sum.inr 2)) := by
  have hne : (Sum.inl 0 : Fin 1 ⊕ Fin 3) ≠ Sum.inr 2 := by simp
  have hbase : ∂_ (Sum.inl 0)
      (fun y : SpaceTime 3 => f (y (Sum.inl 0) - y (Sum.inr 2))) x =
      deriv f (x (Sum.inl 0) - x (Sum.inr 2)) := by
    have h := SpaceTime.deriv_comp_coord_pair (fun a b : ℝ => f (a - b))
      (Sum.inl 0) (Sum.inr 2) x hne (differentiableAt_waveProfile f hf x) (Sum.inl 0)
    have h' : ∂_ (Sum.inl 0)
        (fun y : SpaceTime 3 => f (y (Sum.inl 0) - y (Sum.inr 2))) x =
        deriv (fun s : ℝ => f (s - x (Sum.inr 2))) (x (Sum.inl 0)) := by
      simpa using h
    rw [h', deriv_comp_sub_const]
  rw [SpaceTime.deriv_const_mul_at (Sum.inl 0) c (differentiableAt_waveProfile f hf x), hbase]

/-- The derivative of a wave profile along the propagation direction. -/
private lemma deriv_wave_z (c : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (x : SpaceTime 3) :
    ∂_ (Sum.inr 2) (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) x =
      -(c * deriv f (x (Sum.inl 0) - x (Sum.inr 2))) := by
  have hne : (Sum.inl 0 : Fin 1 ⊕ Fin 3) ≠ Sum.inr 2 := by simp
  have hbase : ∂_ (Sum.inr 2)
      (fun y : SpaceTime 3 => f (y (Sum.inl 0) - y (Sum.inr 2))) x =
      -deriv f (x (Sum.inl 0) - x (Sum.inr 2)) := by
    have h := SpaceTime.deriv_comp_coord_pair (fun a b : ℝ => f (a - b))
      (Sum.inl 0) (Sum.inr 2) x hne (differentiableAt_waveProfile f hf x) (Sum.inr 2)
    have h' : ∂_ (Sum.inr 2)
        (fun y : SpaceTime 3 => f (y (Sum.inl 0) - y (Sum.inr 2))) x =
        deriv (fun t : ℝ => f (x (Sum.inl 0) - t)) (x (Sum.inr 2)) := by
      simpa using h
    rw [h', deriv_comp_const_sub]
  rw [SpaceTime.deriv_const_mul_at (Sum.inr 2) c (differentiableAt_waveProfile f hf x), hbase]
  ring

private lemma deriv_wave_x_zero (c : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) x = 0 :=
  deriv_wave_spatial_zero c f x (Sum.inr 0) (by simp) (by simp)

private lemma deriv_wave_y_zero (c : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) x = 0 :=
  deriv_wave_spatial_zero c f x (Sum.inr 1) (by simp) (by simp)

private lemma deriv_wave_y_zero_neg (c : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => -(c * f (y (Sum.inl 0) - y (Sum.inr 2)))) x = 0 := by
  have hfun : (fun y : SpaceTime 3 => -(c * f (y (Sum.inl 0) - y (Sum.inr 2)))) =
      fun y => (-c) * f (y (Sum.inl 0) - y (Sum.inr 2)) := by
    funext y
    ring
  rw [hfun]
  exact deriv_wave_y_zero (-c) f x

/-- A `TT` wave automatically satisfies the Lorenz gauge condition `∂^k h^{TT}_{kj} = 0`
for any wave profile `f`. -/
lemma ttWave_lorenz_gauge (hPlus hCross : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3)
    (j : Fin 1 ⊕ Fin 3) : IsLorenzGauge (ttWave hPlus hCross f) x j := by
  rw [IsLorenzGauge, lorenzDivergence_eq_sum_diag]
  have htr : ∀ z i, (ttWave hPlus hCross f).traceReversed.hComp z i j =
      (ttWave hPlus hCross f).hComp z i j :=
    fun z i => traceReversed_ttWave hPlus hCross f z i j
  simp_rw [htr]
  rcases j with ⟨j⟩ | j
  · fin_cases j
    simp [ttWave_hComp, SpaceTime.deriv_const_at]
  · fin_cases j <;>
      simp [ttWave_hComp, Fintype.sum_sum_type, Fin.sum_univ_three,
        minkowskiMatrix.inr_i_inr_i, SpaceTime.deriv_const_at,
        deriv_wave_x_zero, deriv_wave_y_zero, deriv_wave_y_zero_neg]

/-!

### A.2. Lorenz gauge and the linearized Einstein equations

The wave profile is `C²` whenever `f` is, and the flat wave operator annihilates every component
of the trace-reversed perturbation. The Lorenz-gauge identity then gives `G^{(1)}_{ij} = 0`.

-/

private lemma contDiffAt_waveProfile (c : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) x := by
  have hlin : ContDiff ℝ 2 (fun y : SpaceTime 3 => y (Sum.inl 0) - y (Sum.inr 2)) :=
    (SpaceTime.contDiff_coord (Sum.inl 0) 2).sub (SpaceTime.contDiff_coord (Sum.inr 2) 2)
  exact contDiffAt_const.mul ((hf.comp hlin).contDiffAt)

/-- The transverse-traceless plane wave has `C²` components. -/
lemma ttWave_isC2At (hPlus hCross : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : SpaceTime 3) : (ttWave hPlus hCross f).IsC2At x := by
  intro i j
  simp only [ttWave_hComp]
  split_ifs with h1 h2 h3
  · exact contDiffAt_waveProfile hPlus f hf x
  · exact (contDiffAt_waveProfile hPlus f hf x).neg
  · exact contDiffAt_waveProfile hCross f hf x
  · exact contDiffAt_const

private lemma minkowskiDalembertian_zero (x : SpaceTime 3) :
    CoordinateMetric.minkowskiDalembertian (fun _ : SpaceTime 3 => (0 : ℝ)) x = 0 := by
  rw [minkowskiDalembertian_eq_sum_diag]
  simp [SpaceTime.deriv_const_at]

private lemma minkowskiDalembertian_wave (c : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : SpaceTime 3) :
    CoordinateMetric.minkowskiDalembertian
      (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) x = 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)
  have htime1 : ∂_ (Sum.inl 0)
      (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) =
      fun y => c * deriv f (y (Sum.inl 0) - y (Sum.inr 2)) := by
    funext y
    exact deriv_wave_time c f hf1 y
  have hz1 : ∂_ (Sum.inr 2)
      (fun y : SpaceTime 3 => c * f (y (Sum.inl 0) - y (Sum.inr 2))) =
      fun y => -(c * deriv f (y (Sum.inl 0) - y (Sum.inr 2))) := by
    funext y
    exact deriv_wave_z c f hf1 y
  have hx1 : ∀ y, ∂_ (Sum.inr 0)
      (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y = 0 :=
    fun y => deriv_wave_x_zero c f y
  have hy1 : ∀ y, ∂_ (Sum.inr 1)
      (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y = 0 :=
    fun y => deriv_wave_y_zero c f y
  have htime2 : ∂_ (Sum.inl 0)
      (fun y : SpaceTime 3 => ∂_ (Sum.inl 0)
        (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y) x =
      c * deriv (deriv f) (x (Sum.inl 0) - x (Sum.inr 2)) := by
    rw [htime1]
    exact deriv_wave_time c (deriv f) hf2 x
  have hz2 : ∂_ (Sum.inr 2)
      (fun y : SpaceTime 3 => ∂_ (Sum.inr 2)
        (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y) x =
      c * deriv (deriv f) (x (Sum.inl 0) - x (Sum.inr 2)) := by
    rw [hz1]
    have hneg : (fun y : SpaceTime 3 => -(c * deriv f (y (Sum.inl 0) - y (Sum.inr 2)))) =
        fun y => (-c) * deriv f (y (Sum.inl 0) - y (Sum.inr 2)) := by
      funext y; ring
    rw [hneg, deriv_wave_z (-c) (deriv f) hf2 x]
    ring
  have hx2 : ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => ∂_ (Sum.inr 0)
        (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y) x = 0 := by
    have hfun : (fun y : SpaceTime 3 => ∂_ (Sum.inr 0)
        (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y) = fun _ => 0 := by
      funext y
      exact hx1 y
    rw [hfun, SpaceTime.deriv_const_at]
  have hy2 : ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => ∂_ (Sum.inr 1)
        (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y) x = 0 := by
    have hfun : (fun y : SpaceTime 3 => ∂_ (Sum.inr 1)
        (fun z : SpaceTime 3 => c * f (z (Sum.inl 0) - z (Sum.inr 2))) y) = fun _ => 0 := by
      funext y
      exact hy1 y
    rw [hfun, SpaceTime.deriv_const_at]
  rw [minkowskiDalembertian_eq_sum_diag]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]
  rw [htime2, hx2, hy2, hz2]
  ring

/-- Every transverse-traceless gravitational wave with `C²` profile `f` satisfies the linearized
vacuum Einstein equations `G^{(1)}_{ij} = 0`. -/
lemma ttWave_linearizedEinstein_zero (hPlus hCross : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) :
    linearizedEinstein (ttWave hPlus hCross f) x i j = 0 := by
  have hc : (ttWave hPlus hCross f).IsC2At x := ttWave_isC2At hPlus hCross f hf x
  have hlz : ∀ᶠ y in nhds x, ∀ k, IsLorenzGauge (ttWave hPlus hCross f) y k :=
    Filter.Eventually.of_forall fun y k => ttWave_lorenz_gauge hPlus hCross f y k
  rw [linearizedEinstein_lorenz_gauge (ttWave hPlus hCross f) x hc hlz i j]
  have htr : (fun y => (ttWave hPlus hCross f).traceReversed.hComp y i j) =
      fun y => (ttWave hPlus hCross f).hComp y i j := by
    funext y
    exact traceReversed_ttWave hPlus hCross f y i j
  rw [htr]
  have hcomp : (fun y : SpaceTime 3 => (ttWave hPlus hCross f).hComp y i j) =
      fun y => if i = Sum.inr 0 ∧ j = Sum.inr 0 then
          hPlus * f (y (Sum.inl 0) - y (Sum.inr 2))
        else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
          -(hPlus * f (y (Sum.inl 0) - y (Sum.inr 2)))
        else if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
          hCross * f (y (Sum.inl 0) - y (Sum.inr 2))
        else 0 := by
    funext y
    exact ttWave_hComp hPlus hCross f y i j
  rw [hcomp]
  by_cases h1 : i = Sum.inr 0 ∧ j = Sum.inr 0
  · have hfun : (fun y : SpaceTime 3 =>
        if i = Sum.inr 0 ∧ j = Sum.inr 0 then
          hPlus * f (y (Sum.inl 0) - y (Sum.inr 2))
        else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
          -(hPlus * f (y (Sum.inl 0) - y (Sum.inr 2)))
        else if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
          hCross * f (y (Sum.inl 0) - y (Sum.inr 2))
        else 0) =
        fun y => hPlus * f (y (Sum.inl 0) - y (Sum.inr 2)) := by
      funext y
      simp [h1]
    rw [hfun, minkowskiDalembertian_wave hPlus f hf x]
    ring
  · by_cases h2 : i = Sum.inr 1 ∧ j = Sum.inr 1
    · have hfun : (fun y : SpaceTime 3 =>
          if i = Sum.inr 0 ∧ j = Sum.inr 0 then
            hPlus * f (y (Sum.inl 0) - y (Sum.inr 2))
          else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
            -(hPlus * f (y (Sum.inl 0) - y (Sum.inr 2)))
          else if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
            hCross * f (y (Sum.inl 0) - y (Sum.inr 2))
          else 0) =
          fun y => (-hPlus) * f (y (Sum.inl 0) - y (Sum.inr 2)) := by
        funext y
        simp [h2]
      rw [hfun, minkowskiDalembertian_wave (-hPlus) f hf x]
      ring
    · by_cases h3 : (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0)
      · have hfun : (fun y : SpaceTime 3 =>
            if i = Sum.inr 0 ∧ j = Sum.inr 0 then
              hPlus * f (y (Sum.inl 0) - y (Sum.inr 2))
            else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
              -(hPlus * f (y (Sum.inl 0) - y (Sum.inr 2)))
            else if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
              hCross * f (y (Sum.inl 0) - y (Sum.inr 2))
            else 0) =
            fun y => hCross * f (y (Sum.inl 0) - y (Sum.inr 2)) := by
          funext y
          simp [h1, h2, h3]
        rw [hfun, minkowskiDalembertian_wave hCross f hf x]
        ring
      · have hfun : (fun y : SpaceTime 3 =>
            if i = Sum.inr 0 ∧ j = Sum.inr 0 then
              hPlus * f (y (Sum.inl 0) - y (Sum.inr 2))
            else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
              -(hPlus * f (y (Sum.inl 0) - y (Sum.inr 2)))
            else if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
              hCross * f (y (Sum.inl 0) - y (Sum.inr 2))
            else 0) = fun _ : SpaceTime 3 => 0 := by
          funext y
          simp [h1, h2, h3]
        rw [hfun, minkowskiDalembertian_zero x]
        ring

end Metrics.Linearized

end GeneralRelativity
