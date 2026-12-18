/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Schwarzschild
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.ReissnerNordstromDeSitter
public import PhyslibAlpha.Cosmology.FLRW.FriedmannEquations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Explicit-solution cross-checks

## i. Overview

This module records the current-API explicit-development verifications for the
unblocked symmetric spacetimes: Schwarzschild is a vacuum solution,
Schwarzschild–de Sitter satisfies `G_{ij} + Λ g_{ij} = 0`, and an FLRW
spacetime with a comoving perfect fluid satisfies the Einstein field equations
exactly when the first- and second-order Friedmann equations hold. These are
the metric-pipeline halves of the explicit-solution obligations in
`InitialData.ExplicitDevelopmentObligations`; a Kerr curvature module is not
yet available, so no full four-spacetime certificate is constructed here.

## ii. Key results

- `schwarzschild_explicit_development` : the Schwarzschild metric satisfies the
  four-dimensional vacuum Einstein equations at every regular chart point.
- `sds_explicit_development` : the Schwarzschild–de Sitter metric satisfies
  `G_{ij} + Λ g_{ij} = 0` at every regular chart point.
- `flrw_explicit_development` : Einstein's equations for an FLRW metric with a
  comoving perfect fluid are equivalent to the two Friedmann equations.

## iii. Table of contents

- A. Schwarzschild and Schwarzschild–de Sitter
- B. FLRW Einstein–Friedmann equivalence

## iv. References

* R. M. Wald, *General Relativity*, University of Chicago Press, 1984.
  [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019,
  Ch. 5-8. [ref: Carroll1997]

-/

@[expose] public section

open scoped Topology

open GeneralRelativity

namespace GeneralRelativity.InitialData

/-! ## A. Schwarzschild and Schwarzschild–de Sitter -/

/-- The second radial derivative of the Schwarzschild profile is `f'' = -4M/r³`
away from `r = 0`. -/
private lemma schwarzschild_deriv_deriv (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (Metrics.Spherical.schwarzschild M).metricFn) r = -4 * M / r ^ 3 := by
  have heq : deriv (Metrics.Spherical.schwarzschild M).metricFn =ᶠ[nhds r]
      fun s => 2 * M * (s ^ 2)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [Metrics.Spherical.schwarzschild_deriv M hs, div_eq_mul_inv]
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => 2 * M * (s ^ 2)⁻¹)
      (2 * M * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    simpa using ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * M)
  have hval : -4 * M / r ^ 3 = 2 * M * (-(2 * r) / (r ^ 2) ^ 2) := by
    field_simp
    ring
  rw [hval]
  exact h1.deriv

/-- **Schwarzschild explicit-development verification**: the Schwarzschild
metric satisfies the four-dimensional vacuum Einstein equations at every
regular chart point. -/
lemma schwarzschild_explicit_development (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ Metrics.Spherical.regular (Metrics.Spherical.schwarzschild M)) :
    ∀ i j : Fin 1 ⊕ Fin 3,
      (Metrics.Spherical.toCoordinateMetric (Metrics.Spherical.schwarzschild M)).einsteinComp
        x i j = 0 := by
  have hr : Metrics.Spherical.radius x ≠ 0 := hx.1
  have hf0 : (Metrics.Spherical.schwarzschild M).metricFn (Metrics.Spherical.radius x) ≠ 0 :=
    hx.2.1
  have hcont := (Metrics.Spherical.schwarzschild_differentiableAt M hr).continuousAt
  have hd := Metrics.Spherical.schwarzschild_eventually_differentiableAt M hr
  have hfd := Metrics.Spherical.schwarzschild_differentiableAt M hr
  have hfd' := Metrics.Spherical.schwarzschild_deriv_differentiableAt M hr
  have h1 : Metrics.Spherical.radius x *
        deriv (Metrics.Spherical.schwarzschild M).metricFn (Metrics.Spherical.radius x) +
        (Metrics.Spherical.schwarzschild M).metricFn (Metrics.Spherical.radius x) = 1 := by
    rw [Metrics.Spherical.schwarzschild_deriv M hr]
    simp [Metrics.Spherical.schwarzschild]
    field_simp [hr]
    ring
  have h2 : Metrics.Spherical.radius x *
        deriv (deriv (Metrics.Spherical.schwarzschild M).metricFn)
          (Metrics.Spherical.radius x) +
        2 * deriv (Metrics.Spherical.schwarzschild M).metricFn
          (Metrics.Spherical.radius x) = 0 := by
    rw [schwarzschild_deriv_deriv M hr, Metrics.Spherical.schwarzschild_deriv M hr]
    field_simp [hr]
    ring
  have hdiag := Metrics.Spherical.einstein_eq_zero_of_vacuum
    (Metrics.Spherical.schwarzschild M) x hx hcont hd hfd hf0 hfd' h1 h2
  intro i j
  by_cases hij : i = j
  · subst hij
    rcases i with i0 | i'
    · fin_cases i0
      exact hdiag.1
    · fin_cases i'
      · exact hdiag.2.1
      · exact hdiag.2.2.1
      · exact hdiag.2.2.2
  · exact Metrics.Spherical.schwarzschild_einsteinComp_eq_zero M x hx hij

/-- **Schwarzschild–de Sitter explicit-development verification**: the
Kottler metric satisfies `G_{ij} + Λ g_{ij} = 0` at every regular chart
point. -/
lemma sds_explicit_development (M Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ Metrics.Spherical.regular (Metrics.Spherical.schwarzschildDeSitter M Λ)) :
    ∀ i j : Fin 1 ⊕ Fin 3,
      (Metrics.Spherical.toCoordinateMetric
          (Metrics.Spherical.schwarzschildDeSitter M Λ)).einsteinComp x i j +
        Λ * Metrics.Spherical.gComp (Metrics.Spherical.schwarzschildDeSitter M Λ) x i j = 0 := by
  have hS : Metrics.Spherical.schwarzschildDeSitter M Λ =
      Metrics.Spherical.reissnerNordstromDeSitter M 0 Λ := by
    show (⟨fun r : ℝ => 1 - 2 * M / r - Λ * r ^ 2 / 3⟩ :
        Metrics.Spherical.StaticSphericalMetric) =
      (⟨fun r : ℝ => 1 - 2 * M / r + 0 ^ 2 / r ^ 2 - Λ * r ^ 2 / 3⟩ :
        Metrics.Spherical.StaticSphericalMetric)
    congr 1
    funext r
    ring
  rw [hS] at hx ⊢
  intro i j
  by_cases hij : i = j
  · subst hij
    rcases i with i0 | i'
    · have hi0 : i0 = 0 := Subsingleton.elim i0 0
      rw [hi0]
      have h := Metrics.Spherical.reissnerNordstromDeSitter_einstein_tt M 0 Λ x hx
      norm_num at h
      rw [h, Metrics.Spherical.gComp_tt]
      ring
    · fin_cases i'
      · change (Metrics.Spherical.toCoordinateMetric
            (Metrics.Spherical.reissnerNordstromDeSitter M 0 Λ)).einsteinComp x
              (Sum.inr 0) (Sum.inr 0) +
            Λ * Metrics.Spherical.gComp
              (Metrics.Spherical.reissnerNordstromDeSitter M 0 Λ) x
                (Sum.inr 0) (Sum.inr 0) = 0
        have h := Metrics.Spherical.reissnerNordstromDeSitter_einstein_rr M 0 Λ x hx
        norm_num at h
        rw [h, Metrics.Spherical.gComp_rr]
        ring
      · change (Metrics.Spherical.toCoordinateMetric
            (Metrics.Spherical.reissnerNordstromDeSitter M 0 Λ)).einsteinComp x
              (Sum.inr 1) (Sum.inr 1) +
            Λ * Metrics.Spherical.gComp
              (Metrics.Spherical.reissnerNordstromDeSitter M 0 Λ) x
                (Sum.inr 1) (Sum.inr 1) = 0
        have h := Metrics.Spherical.reissnerNordstromDeSitter_einstein_thetatheta M 0 Λ x hx
        norm_num at h
        rw [h, Metrics.Spherical.gComp_thetatheta]
        ring
      · change (Metrics.Spherical.toCoordinateMetric
            (Metrics.Spherical.reissnerNordstromDeSitter M 0 Λ)).einsteinComp x
              (Sum.inr 2) (Sum.inr 2) +
            Λ * Metrics.Spherical.gComp
              (Metrics.Spherical.reissnerNordstromDeSitter M 0 Λ) x
                (Sum.inr 2) (Sum.inr 2) = 0
        have h := Metrics.Spherical.reissnerNordstromDeSitter_einstein_phiphi M 0 Λ x hx
        norm_num at h
        rw [h, Metrics.Spherical.gComp_phiphi]
        ring
  · rw [Metrics.Spherical.reissnerNordstromDeSitter_einsteinComp_eq_zero M 0 Λ x hx hij,
      Metrics.Spherical.gComp_off _ x hij]
    ring

/-! ## B. FLRW Einstein–Friedmann equivalence -/

/-- **FLRW explicit-development verification**: for an FLRW metric with scale
factor `a` and curvature `k`, the Einstein field equations with cosmological
constant `Λ` and a comoving perfect fluid are equivalent to the first- and
second-order Friedmann equations at every regular chart point. -/
lemma flrw_explicit_development
    (a : ℝ → ℝ) (k Λ G : ℝ) (c : SpeedOfLight) (F : Cosmology.CosmicFluid)
    (x : SpaceTime 3)
    (ha : a (Cosmology.FLRW.FLRWSpacetime.time x) ≠ 0)
    (hr : Cosmology.FLRW.FLRWSpacetime.radius x ≠ 0)
    (hkr : 1 - k * (Cosmology.FLRW.FLRWSpacetime.radius x) ^ 2 ≠ 0)
    (hsin : Real.sin (Cosmology.FLRW.FLRWSpacetime.polar x) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (Cosmology.FLRW.FLRWSpacetime.time x),
      DifferentiableAt ℝ a t)
    (ha2 : DifferentiableAt ℝ (deriv a) (Cosmology.FLRW.FLRWSpacetime.time x)) :
    (∀ i j : Fin 1 ⊕ Fin 3,
        (Cosmology.FLRW.FLRWSpacetime.toCoordinateMetric
            (Cosmology.FLRW.FLRWSpacetime.mk a k)).einsteinComp x i j +
          Λ * Cosmology.FLRW.FLRWSpacetime.gComp
            (Cosmology.FLRW.FLRWSpacetime.mk a k) x i j =
          8 * Real.pi * G / (c : ℝ) ^ 4 *
            Cosmology.FLRW.perfectFluidStressEnergy c
              (Cosmology.FLRW.FLRWSpacetime.mk a k) F x i j) ↔
      ((deriv a (Cosmology.FLRW.FLRWSpacetime.time x) /
            a (Cosmology.FLRW.FLRWSpacetime.time x)) ^ 2 =
          (8 * Real.pi * G / (3 * (c : ℝ) ^ 2)) *
            F.ρ ⟨Cosmology.FLRW.FLRWSpacetime.time x / (c : ℝ)⟩ -
            k / a (Cosmology.FLRW.FLRWSpacetime.time x) ^ 2 + Λ / 3) ∧
        (deriv (deriv a) (Cosmology.FLRW.FLRWSpacetime.time x) /
            a (Cosmology.FLRW.FLRWSpacetime.time x) =
          -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2)) *
            (F.ρ ⟨Cosmology.FLRW.FLRWSpacetime.time x / (c : ℝ)⟩ +
              3 * F.p ⟨Cosmology.FLRW.FLRWSpacetime.time x / (c : ℝ)⟩ / (c : ℝ) ^ 2) +
            Λ / 3) := by
  have hx : x ∈ Cosmology.FLRW.FLRWSpacetime.regular
      (Cosmology.FLRW.FLRWSpacetime.mk a k) := ⟨ha, hr, hkr, hsin⟩
  exact Cosmology.FLRW.FLRWSpacetime.einsteinComp_iff_friedmann
    (Cosmology.FLRW.FLRWSpacetime.mk a k) c Λ G F x hx ha_diff ha2

end GeneralRelativity.InitialData
