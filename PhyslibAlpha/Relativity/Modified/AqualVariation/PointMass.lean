/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Units.WithDim.Basic
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.StandardMuAcceleration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spherical AQUAL point-mass field

The explicit standard-interpolant acceleration, the point-mass AQUAL field, and its
spherical field equation off the source.

## i. Overview

The standard interpolating function gives an explicit field strength solving the AQUAL
field equation, and this yields the spherical point-mass field and its enclosed flux. The
spherical momentum flux is constant off the source, so the point-mass field satisfies the
homogeneous spherical AQUAL field equation `(1/r²) d/dr (r² μ(g/a₀) g) = 0`.

## ii. Key results

- `aqualStandardAcceleration`, `aqualStandardAcceleration_relation` : the explicit
  field strength solving `standardMu (g / a0) * g = g_N`, built from the shared
  `standardMuAcceleration`.
- `aqualPointMassField`, `aqualPointMassField_relation`,
  `aqualPointMassField_flux` : the spherical point-mass field and its enclosed
  AQUAL flux `r² μ(g / a0) g = G M`.
- `aqualSphericalFieldResidual`, `aqualSphericalFieldResidual_eq_zero` : the
  radial AQUAL field residual and its vanishing off the point source.

## iii. Table of contents

- A. The spherical point-mass field
- B. The spherical field equation off the source

## iv. References

* J. Bekenstein, M. Milgrom, *Does the missing mass problem signal the breakdown of
  Newtonian gravity?*, ApJ 286 (1984) 7, Sec. II. [ref: BekensteinMilgrom1984]
* M. Milgrom, *A modification of the Newtonian dynamics as a possible alternative to
  the hidden mass hypothesis*, ApJ 270 (1983) 365, Sec. II. [ref: Milgrom1983a]
-/

@[expose] public section

namespace GeneralRelativity.Modified

open Dimension
open GeneralRelativity.Modified.Common

/-! ## A. The spherical point-mass field -/

/-- Explicit solution of `standardMu (g / a0) * g = g_N` for the field strength `g`,
from the shared `standardMuAcceleration`:
`g = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`. -/
noncomputable def aqualStandardAcceleration (a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) (gN : ℝ) : ℝ :=
  standardMuAcceleration a0.val gN

/-- The explicit field strength solves the AQUAL field equation with the standard
interpolating function: `standardMu (g / a0) * g = g_N`. -/
lemma aqualStandardAcceleration_relation {a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ} {gN : ℝ}
    (ha0 : 0 < a0.val) (hgN : 0 ≤ gN) :
    standardMu (aqualStandardAcceleration a0 gN / a0.val) *
      aqualStandardAcceleration a0 gN = gN :=
  standardMuAcceleration_relation ha0 hgN

/-- The spherical point-mass AQUAL field strength obtained from the standard
interpolating function: `standardMu (g / a0) g = G M / r²`. -/
noncomputable def aqualPointMassField (G : GravitationalConstant) (M : ℝ) (a0 : WithDim (L𝓭 * T𝓭⁻¹ *
    T𝓭⁻¹) ℝ) (r : ℝ) : ℝ :=
  aqualStandardAcceleration a0 ((G : ℝ) * M / r ^ 2)

/-- The point-mass AQUAL field strength is nonnegative. -/
lemma aqualPointMassField_nonneg (G : GravitationalConstant) (M : ℝ) (a0 : WithDim (L𝓭 * T𝓭⁻¹ *
    T𝓭⁻¹) ℝ) (r : ℝ) :
    0 ≤ aqualPointMassField G M a0 r := by
  unfold aqualPointMassField aqualStandardAcceleration
  exact standardMuAcceleration_nonneg _ _

/-- The spherical point-mass field satisfies the AQUAL field equation with the
standard interpolating function at every nonzero radius. -/
lemma aqualPointMassField_relation {G : GravitationalConstant} {M : ℝ} {a0 : WithDim (L𝓭 * T𝓭⁻¹ *
    T𝓭⁻¹) ℝ} {r : ℝ} (ha0 : 0 < a0.val) (hGM : 0 ≤ (G : ℝ) * M)
    (hr : r ≠ 0) :
    standardMu (aqualPointMassField G M a0 r / a0.val) * aqualPointMassField G M a0 r =
      (G : ℝ) * M / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  unfold aqualPointMassField
  exact aqualStandardAcceleration_relation ha0 (div_nonneg hGM hr2.le)

/-- The enclosed spherical AQUAL flux `r² μ(g / a0) g` of the point-mass field
is constant and equals `G M`. -/
lemma aqualPointMassField_flux {G : GravitationalConstant} {M : ℝ} {a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹)
    ℝ} {r : ℝ} (ha0 : 0 < a0.val) (hGM : 0 ≤ (G : ℝ) * M)
    (hr : r ≠ 0) :
    r ^ 2 * (standardMu (aqualPointMassField G M a0 r / a0.val) *
      aqualPointMassField G M a0 r) = (G : ℝ) * M := by
  rw [aqualPointMassField_relation ha0 hGM hr]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- The point-mass AQUAL field is at least the Newtonian `G M / r²`. -/
lemma aqualPointMassField_ge_newtonian {G : GravitationalConstant} {M : ℝ} {a0 : WithDim (L𝓭 * T𝓭⁻¹
    * T𝓭⁻¹) ℝ} {r : ℝ} (ha0 : 0 < a0.val) (hGM : 0 ≤ (G : ℝ) * M) :
    (G : ℝ) * M / r ^ 2 ≤ aqualPointMassField G M a0 r := by
  unfold aqualPointMassField aqualStandardAcceleration
  exact standardMuAcceleration_ge_newtonian ha0 (div_nonneg hGM (sq_nonneg r))

/-- Deep-MOND lower bound for the point-mass field: `a₀ (G M / r²) ≤ g²`. -/
lemma aqualPointMassField_deep_bound {G : GravitationalConstant} {M : ℝ} {a0 : WithDim (L𝓭 * T𝓭⁻¹ *
    T𝓭⁻¹) ℝ} {r : ℝ} (ha0 : 0 ≤ a0.val) (hGM : 0 ≤ (G : ℝ) * M) :
    a0.val * ((G : ℝ) * M / r ^ 2) ≤ aqualPointMassField G M a0 r ^ 2 := by
  unfold aqualPointMassField aqualStandardAcceleration
  exact standardMuAcceleration_deep_bound ha0 (div_nonneg hGM (sq_nonneg r))

/-! ## B. The spherical field equation off the source -/

/-- The enclosed spherical AQUAL momentum `r² μ(g / a0) g` of the standard-interpolant
point-mass field. -/
noncomputable def aqualSphericalMomentum (G : GravitationalConstant) (M : ℝ) (a0 : WithDim (L𝓭 *
    T𝓭⁻¹ * T𝓭⁻¹) ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * (standardMu (aqualPointMassField G M a0 r / a0.val) *
    aqualPointMassField G M a0 r)

/-- Off the source the enclosed spherical AQUAL momentum is constant and equals `G M`. -/
lemma aqualSphericalMomentum_eq {G : GravitationalConstant} {M : ℝ} {a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹)
    ℝ} {r : ℝ} (ha0 : 0 < a0.val) (hGM : 0 ≤ (G : ℝ) * M)
    (hr : r ≠ 0) : aqualSphericalMomentum G M a0 r = (G : ℝ) * M := by
  exact aqualPointMassField_flux ha0 hGM hr

/-- The spherical AQUAL field residual `(1/r²) d/dr (r² μ(g/a0) g)` of the point-mass field. -/
noncomputable def aqualSphericalFieldResidual (G : GravitationalConstant) (M : ℝ) (a0 : WithDim (L𝓭
    * T𝓭⁻¹ * T𝓭⁻¹) ℝ) (r : ℝ) : ℝ :=
  deriv (fun s : ℝ => aqualSphericalMomentum G M a0 s) r / r ^ 2

/-- Away from the point mass, the spherical AQUAL point-mass field satisfies the homogeneous
spherical field equation `(1/r²) d/dr (r² μ(g/a0) g) = 0`. -/
lemma aqualSphericalFieldResidual_eq_zero {G : GravitationalConstant} {M : ℝ} {a0 : WithDim (L𝓭 *
    T𝓭⁻¹ * T𝓭⁻¹) ℝ} {r : ℝ} (ha0 : 0 < a0.val) (hGM : 0 ≤ (G : ℝ) * M)
    (hr : r ≠ 0) : aqualSphericalFieldResidual G M a0 r = 0 := by
  have heq : (fun s : ℝ => aqualSphericalMomentum G M a0 s) =ᶠ[nhds r] fun _ => (G : ℝ) * M := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    exact aqualSphericalMomentum_eq ha0 hGM hs
  unfold aqualSphericalFieldResidual
  rw [heq.deriv_eq]
  simp

end GeneralRelativity.Modified
