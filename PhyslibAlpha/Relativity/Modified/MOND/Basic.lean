/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.NewtonianGravity
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Modified Newtonian Dynamics (MOND)

Structural properties of Milgrom's modified inertia/gravity acceleration law and interpolating
functions.

## i. Overview

Milgrom's MOND relates the true acceleration `a` to the Newtonian gravitational acceleration
`g_N = G M / r²` via `μ(a / a₀) a = g_N`, where `a₀` is a universal acceleration scale and
`μ` is an interpolating function satisfying `μ(x) → 1` for `x ≫ 1` and `μ(x) ~ x` for `x ≪ 1`.

This module formalises `MONDTheory`, the Newtonian limit (`μ = 1`), the deep-MOND regime
(`a = √(a₀ g_N)` yielding flat rotation curves with constant `v⁴ = G M a₀`), the contrast with
Keplerian Newtonian velocities (circular speeds differ between radii `r₁ ≠ r₂`), the bounds and
asymptotics of the simple (`x / (1 + x)`), exponential (`1 - exp(-x)`), and shared standard
(`x / √(1 + x²)`) interpolating functions, the explicit simple-MOND and standard-MOND acceleration solutions,
rotation-curve relations for general interpolating functions, and the bridge to Physlib's
classical Newtonian acceleration.

## ii. Key results

- `MONDTheory`, `newtonianAcceleration`, `MONDTheory.deepMONDAcceleration`,
  `MONDTheory.Relation` : MOND theory parameterized by `a₀`, Newtonian point-mass acceleration,
  deep-MOND acceleration, and the MOND interpolating relation.
- `MONDTheory.newtonian_limit`, `MONDTheory.flat_rotation`, `newtonian_velocity_ne` :
  Newtonian recovery, flat rotation curves `v⁴ = G M a₀`, and Keplerian decline.
- `MONDTheory.acceleration_ge_newtonian`, `MONDTheory.deepMOND_le_acceleration`,
  `MONDTheory.deepMOND_relation` : the interpolated acceleration is bounded by the Newtonian and
  deep-MOND laws, and the deep-MOND law satisfies the MOND relation.
- `circularSpeedSq`, `MONDTheory.rotation_curve_relation`, `newtonian_circularSpeedSq`,
  `newtonian_circularSpeedSq_strictAnti`, `MONDTheory.flat_rotation_sq_eq` : the rotation-curve
  relation for arbitrary interpolating functions, Newtonian circular speeds and their decline,
  and radius independence of the deep-MOND speed.
- `simpleMu`, `exponentialMu`, `standardMu` : the simple, exponential, and standard interpolating
  functions with their bounds, deep-MOND limits, and high-acceleration Newtonian limits.
- `MONDTheory.simpleMONDAcceleration`, `MONDTheory.simpleMONDAcceleration_relation` : the explicit
  nonnegative acceleration solving the MOND relation for the simple interpolating function.
- `MONDTheory.standardMONDAcceleration`, `MONDTheory.standardMONDAcceleration_relation` : the
  explicit acceleration solving the MOND relation for the shared standard interpolating function,
  with its Newtonian and deep-MOND bounds and rotation-curve relation.
- `MONDTheory.standardPointMassField`, `MONDTheory.standardPointMassField_flux` : the explicit
  standard-MOND point-mass field and its enclosed flux `r² μ(g/a₀) g = G M`.
- `MONDTheory.transitionRadius`, `MONDTheory.transition_circularSpeedSq_fourth` : the MOND
  transition radius where `g_N = a₀` and the baryonic Tully–Fisher relation at that radius.
- `sphericalNewtonianAcceleration`, `MONDTheory.standardSphericalField`,
  `MONDTheory.standardSphericalField_flux`, `MONDTheory.spherical_deepMOND_circularSpeedSq` :
  the MOND field and enclosed flux of an extended spherical source, and its deep-MOND circular
  speed.
- `norm_pairGravityAcceleration_eq_newtonianAcceleration` : agreement with Physlib's classical
  `pairGravityAcceleration`.

## iii. Table of contents

- A. The MOND relation and flat rotation curves
- B. Rotation curves
- C. Interpolating functions
- D. Simple-MOND acceleration solution
- E. Bridge to Physlib Newtonian gravity
- F. Standard-MOND acceleration solution
- G. Standard-MOND point mass and transition scale
- H. Extended spherical sources

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II.
  [ref: Milgrom1983a]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics: Implications for Galaxies*, *The
  Astrophysical Journal* 270, pp. 371-383 (1983), Sec. II. [ref: Milgrom1983b]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics: Implications for Galaxy Systems*,
  *The Astrophysical Journal* 270, pp. 384-389 (1983). [ref: Milgrom1983c]
* Jacob Bekenstein and Mordehai Milgrom, *Does the Missing Mass Problem Signal the Breakdown of
  Newtonian Gravity?*, *The Astrophysical Journal* 286, pp. 7-14 (1984), Sec. II.
  [ref: BekensteinMilgrom1984]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 5-6
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOND

open GeneralRelativity.Modified.Common

/-!

## A. The MOND relation and flat rotation curves

At accelerations below `T.a0`, `T.deepMONDAcceleration` replaces Keplerian orbital decay with
asymptotically flat circular speeds satisfying `v⁴ = G M a₀`.

-/

/-- Milgrom's Modified Newtonian Dynamics (MOND) theory parameterized by the universal
acceleration scale `a₀`. -/
structure MONDTheory where
  /-- Critical transition acceleration scale `a₀`. -/
  a0 : ℝ

/-- Newtonian gravitational acceleration `G.val M / r²` of a point mass `M`. -/
noncomputable def newtonianAcceleration (G : GravitationalConstant) (M r : ℝ) : ℝ :=
  G.val * M / r ^ 2

/-- Deep-MOND acceleration `√(T.a0 g_N)` for a `MONDTheory`, solving `μ(a / a₀) a = g_N` when
`μ(x) = x`. -/
noncomputable def MONDTheory.deepMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  Real.sqrt (T.a0 * gN)

/-- The MOND interpolating relation `μ(a / T.a0) * a = g_N` for a `MONDTheory`. -/
def MONDTheory.Relation (T : MONDTheory) (μ : ℝ → ℝ) (a gN : ℝ) : Prop :=
  μ (a / T.a0) * a = gN

/-- Newtonian limit: where the interpolating function saturates at `1`, MOND reproduces
Newtonian acceleration `a = g_N`. -/
lemma MONDTheory.newtonian_limit (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (hμ : μ (a / T.a0) = 1) (h : T.Relation μ a gN) : a = gN := by
  simpa [MONDTheory.Relation, hμ] using h

/-- Square of the deep-MOND acceleration: `T.deepMONDAcceleration g_N ^ 2 = T.a0 * g_N`. -/
lemma MONDTheory.deepMONDAcceleration_sq (T : MONDTheory) {gN : ℝ} (h : 0 ≤ T.a0 * gN) :
    T.deepMONDAcceleration gN ^ 2 = T.a0 * gN := by
  simp [MONDTheory.deepMONDAcceleration, Real.sq_sqrt h]

/-- Flat rotation curves from MOND: with `v² = a r` and the deep-MOND acceleration law,
`v⁴ = G.val M T.a0` (the baryonic Tully–Fisher relation), independent of radius `r`. -/
lemma MONDTheory.flat_rotation (T : MONDTheory) (G : GravitationalConstant) (M r : ℝ)
    (hr : r ≠ 0) (h : 0 ≤ T.a0 * (G.val * M / r ^ 2)) :
    (T.deepMONDAcceleration (newtonianAcceleration G M r) * r) ^ 2 = G.val * M * T.a0 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  simp only [newtonianAcceleration] at h ⊢
  rw [mul_pow, T.deepMONDAcceleration_sq h, mul_assoc, div_mul_cancel₀ _ hr2]
  ring

/-- Contrast with Newtonian dynamics: with a fixed positive enclosed mass `M ≠ 0`, two distinct
radii cannot share the same circular velocity squared. -/
lemma newtonian_velocity_ne (G : GravitationalConstant) (M r₁ r₂ : ℝ) (hM : M ≠ 0)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (h : r₁ ≠ r₂) :
    (G.val * M) / r₁ ≠ (G.val * M) / r₂ := by
  have hGM : G.val * M ≠ 0 := mul_ne_zero G.pos.ne' hM
  intro heq
  rw [div_eq_div_iff hr₁ hr₂] at heq
  exact h (mul_left_cancel₀ hGM heq).symm

/-- If the interpolating function does not exceed `1`, a nonnegative acceleration satisfying the
MOND relation is at least the Newtonian acceleration. -/
lemma MONDTheory.acceleration_ge_newtonian (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (ha : 0 ≤ a) (hμ : μ (a / T.a0) ≤ 1) (h : T.Relation μ a gN) : gN ≤ a := by
  calc
    gN = μ (a / T.a0) * a := h.symm
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right hμ ha
    _ = a := one_mul a

/-- If the interpolating function does not exceed the identity and `a` is nonnegative, the
interpolated acceleration is at least the deep-MOND acceleration `√(a₀ g_N)`. -/
lemma MONDTheory.deepMOND_le_acceleration (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (ha : 0 ≤ a) (ha0 : 0 < T.a0) (hμ : μ (a / T.a0) ≤ a / T.a0)
    (h : T.Relation μ a gN) :
    T.deepMONDAcceleration gN ≤ a := by
  have hstep : gN ≤ (a / T.a0) * a := by
    rw [← h]
    exact mul_le_mul_of_nonneg_right hμ ha
  have hsq : T.a0 * gN ≤ a ^ 2 := by
    calc
      T.a0 * gN ≤ T.a0 * ((a / T.a0) * a) := mul_le_mul_of_nonneg_left hstep ha0.le
      _ = a ^ 2 := by
        field_simp [ha0.ne']
  rw [MONDTheory.deepMONDAcceleration, Real.sqrt_le_left ha]
  exact hsq

/-- The deep-MOND acceleration satisfies the MOND relation with the identity interpolating
function, for positive `a₀` and nonnegative Newtonian acceleration. -/
lemma MONDTheory.deepMOND_relation (T : MONDTheory) (ha0 : 0 < T.a0) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.Relation (fun x => x) (T.deepMONDAcceleration gN) gN := by
  have hprod : 0 ≤ T.a0 * gN := mul_nonneg ha0.le hgN
  simp only [MONDTheory.Relation, MONDTheory.deepMONDAcceleration]
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt hprod]
  field_simp [ha0.ne']

/-!

## B. Rotation curves

Circular speeds follow from the centripetal acceleration via `v² = a r`. Substituting the MOND
relation gives a rotation-curve relation for any interpolating function; in the Newtonian case
it reduces to the Keplerian speed `v² = G M / r`, while in the deep-MOND regime the speed is
independent of radius.

-/

/-- Squared circular orbital speed `v² = a r` at radius `r` for centripetal acceleration `a`. -/
def circularSpeedSq (a r : ℝ) : ℝ := a * r

/-- Rotation-curve relation for an arbitrary interpolating function: if the centripetal
acceleration `a` satisfies `μ(a / a₀) a = g_N` at radius `r`, then
`v² μ(a / a₀) = G M / r` with `v² = a r`. -/
lemma MONDTheory.rotation_curve_relation (T : MONDTheory) (G : GravitationalConstant)
    (M r a : ℝ) (μ : ℝ → ℝ) (hr : r ≠ 0)
    (h : T.Relation μ a (newtonianAcceleration G M r)) :
    circularSpeedSq a r * μ (a / T.a0) = G.val * M / r := by
  calc
    circularSpeedSq a r * μ (a / T.a0) = (μ (a / T.a0) * a) * r := by
      simp only [circularSpeedSq]
      ring
    _ = newtonianAcceleration G M r * r := by rw [h]
    _ = G.val * M / r := by
      simp only [newtonianAcceleration]
      field_simp [hr]

/-- The Newtonian circular speed squared `v² = G M / r` at radius `r`. -/
lemma newtonian_circularSpeedSq (G : GravitationalConstant) (M r : ℝ) (hr : r ≠ 0) :
    circularSpeedSq (newtonianAcceleration G M r) r = G.val * M / r := by
  simp only [circularSpeedSq, newtonianAcceleration]
  field_simp [hr]

/-- Keplerian decline: for a positive enclosed mass the Newtonian circular speed squared
decreases strictly with radius. -/
lemma newtonian_circularSpeedSq_strictAnti (G : GravitationalConstant) {M r₁ r₂ : ℝ}
    (hM : 0 < M) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) :
    circularSpeedSq (newtonianAcceleration G M r₂) r₂ <
      circularSpeedSq (newtonianAcceleration G M r₁) r₁ := by
  have hr₂pos : 0 < r₂ := lt_trans hr₁ hr₂
  rw [newtonian_circularSpeedSq G M r₂ hr₂pos.ne',
    newtonian_circularSpeedSq G M r₁ hr₁.ne']
  have hGM : 0 < G.val * M := mul_pos G.pos hM
  rw [div_lt_div_iff₀ hr₂pos hr₁]
  exact mul_lt_mul_of_pos_left hr₂ hGM

/-- In the Newtonian limit the rotation curve satisfies `v² = G M / r` at every nonzero
radius. -/
lemma MONDTheory.newtonian_rotation_curve (T : MONDTheory) (G : GravitationalConstant)
    (M r a : ℝ) (μ : ℝ → ℝ) (hr : r ≠ 0) (hμ : μ (a / T.a0) = 1)
    (h : T.Relation μ a (newtonianAcceleration G M r)) :
    circularSpeedSq a r = G.val * M / r := by
  rw [circularSpeedSq, T.newtonian_limit μ hμ h]
  exact newtonian_circularSpeedSq G M r hr

/-- The deep-MOND rotation speed squared is independent of radius: two nonzero radii with
nonnegative `a₀ g_N` give the same `v⁴`. -/
lemma MONDTheory.flat_rotation_sq_eq (T : MONDTheory) (G : GravitationalConstant) (M r₁ r₂ : ℝ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h₁ : 0 ≤ T.a0 * (newtonianAcceleration G M r₁))
    (h₂ : 0 ≤ T.a0 * (newtonianAcceleration G M r₂)) :
    (circularSpeedSq (T.deepMONDAcceleration (newtonianAcceleration G M r₁)) r₁) ^ 2 =
      (circularSpeedSq (T.deepMONDAcceleration (newtonianAcceleration G M r₂)) r₂) ^ 2 := by
  rw [circularSpeedSq, circularSpeedSq, T.flat_rotation G M r₁ hr₁ h₁,
    T.flat_rotation G M r₂ hr₂ h₂]

/-!

## C. Interpolating functions

The simple interpolating function `simpleMu`, the exponential interpolating function
`exponentialMu`, and the shared standard interpolating function `standardMu` from
`Modified.Common.StandardMu` interpolate between `μ(x) ~ x` at low accelerations and `μ(x) → 1`
in the Newtonian regime `x → ∞`.

-/

/-- The simple MOND interpolating function `μ(x) = x / (1 + x)`. -/
noncomputable def simpleMu (x : ℝ) : ℝ := x / (1 + x)

/-- The simple interpolating function vanishes at zero. -/
lemma simpleMu_zero : simpleMu 0 = 0 := by
  simp [simpleMu]

/-- For positive `x`, `0 < simpleMu x < 1`. -/
lemma simpleMu_bounds {x : ℝ} (hx : 0 < x) : 0 < simpleMu x ∧ simpleMu x < 1 := by
  have h1 : 0 < 1 + x := by linarith
  refine ⟨div_pos hx h1, ?_⟩
  rw [simpleMu, div_lt_one h1]
  linarith

/-- The simple interpolating function is bounded by the identity on the nonnegative axis. -/
lemma simpleMu_le_self {x : ℝ} (hx : 0 ≤ x) : simpleMu x ≤ x := by
  have h1 : 0 < 1 + x := by linarith
  rw [simpleMu, div_le_iff₀ h1]
  nlinarith [sq_nonneg x]

/-- Weak-field (deep-MOND) limit of the simple interpolating function: `μ(x) / x → 1` as
`x → 0` through nonzero values. -/
lemma tendsto_simpleMu_div_self :
    Filter.Tendsto (fun x => simpleMu x / x) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
  have h : (fun x => simpleMu x / x) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      (fun x => 1 / (1 + x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    simp only [simpleMu]
    field_simp [hx0]
  have h' : Filter.Tendsto (fun x : ℝ => 1 / (1 + x))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
    have hc : ContinuousAt (fun x : ℝ => 1 / (1 + x)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (a := 0) (s := ({0}ᶜ : Set ℝ))))
  exact h'.congr' h.symm

/-- In the Newtonian regime `x → ∞`, the simple interpolating function approaches `1`. -/
lemma simpleMu_tendsto_atTop :
    Filter.Tendsto simpleMu Filter.atTop (nhds 1) := by
  have hden : Filter.Tendsto (fun x : ℝ => 1 + x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun b => Filter.eventually_atTop.2 ⟨b - 1, fun x hx => by linarith⟩
  have h1 : Filter.Tendsto (fun x : ℝ => 1 / (1 + x)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Filter.Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h1
  refine Filter.Tendsto.congr' ?_ hsub
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  have hden : 1 + x ≠ 0 := by linarith
  simp only [simpleMu]
  field_simp
  ring

/-- The exponential MOND interpolating function `μ(x) = 1 - exp(-x)`. -/
noncomputable def exponentialMu (x : ℝ) : ℝ := 1 - Real.exp (-x)

/-- The exponential interpolating function vanishes at zero. -/
lemma exponentialMu_zero : exponentialMu 0 = 0 := by
  simp [exponentialMu]

/-- The exponential interpolating function is positive for positive acceleration. -/
lemma exponentialMu_pos {x : ℝ} (hx : 0 < x) : 0 < exponentialMu x := by
  simp only [exponentialMu]
  have h : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- For positive acceleration, the exponential interpolating function lies strictly between `0`
and `1`. -/
lemma exponentialMu_bounds {x : ℝ} (hx : 0 < x) :
    0 < exponentialMu x ∧ exponentialMu x < 1 := by
  refine ⟨exponentialMu_pos hx, ?_⟩
  simp only [exponentialMu]
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  linarith

/-- The exponential interpolating function is bounded by the identity everywhere. -/
lemma exponentialMu_le_self (x : ℝ) : exponentialMu x ≤ x := by
  have h := Real.add_one_le_exp (-x)
  simp only [exponentialMu]
  linarith

/-- Weak-field (deep-MOND) limit of the exponential interpolating function: `μ(x) / x → 1` as
`x → 0` through nonzero values. -/
lemma tendsto_exponentialMu_div_self :
    Filter.Tendsto (fun x => exponentialMu x / x) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
  have hlin : HasDerivAt (fun x : ℝ => -x) (-1) 0 := hasDerivAt_neg' (0 : ℝ)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    have h := hlin.exp
    simpa only [neg_zero, Real.exp_zero, one_mul] using h
  have hderiv : HasDerivAt exponentialMu 1 0 := by
    have h := hexp.const_sub (1 : ℝ)
    change HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0
    convert h using 1
    norm_num
  have hslope := hderiv.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  simp only [exponentialMu, smul_eq_mul]
  field_simp [hx0]
  simp only [neg_zero, zero_add, Real.exp_zero]
  ring

/-- In the Newtonian regime `x → ∞`, the exponential interpolating function approaches `1`. -/
lemma exponentialMu_tendsto_atTop :
    Filter.Tendsto exponentialMu Filter.atTop (nhds 1) := by
  have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hsub : Filter.Tendsto (fun x : ℝ => 1 - Real.exp (-x)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  change Filter.Tendsto (fun x : ℝ => 1 - Real.exp (-x)) Filter.atTop (nhds 1)
  exact hsub

/-!

## D. Simple-MOND acceleration solution

For the simple interpolating function `simpleMu`, the MOND relation `μ(a / a₀) a = g_N` reduces
to the quadratic `a² = g_N (a₀ + a)`, whose nonnegative root gives an explicit acceleration.

-/

/-- Explicit simple-MOND acceleration solving `simpleMu (a / T.a0) * a = g_N`: the nonnegative
root `(g_N + √(g_N² + 4 a₀ g_N)) / 2` of `a² - g_N a - a₀ g_N = 0`. -/
noncomputable def MONDTheory.simpleMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  (gN + Real.sqrt (gN ^ 2 + 4 * T.a0 * gN)) / 2

/-- For nonnegative `a₀` and `g_N`, the simple-MOND acceleration is nonnegative. -/
lemma MONDTheory.simpleMONDAcceleration_nonneg (T : MONDTheory) (ha0 : 0 ≤ T.a0) {gN : ℝ}
    (hgN : 0 ≤ gN) : 0 ≤ T.simpleMONDAcceleration gN := by
  have hsq : 0 ≤ gN ^ 2 + 4 * T.a0 * gN := by positivity
  have hroot : 0 ≤ Real.sqrt (gN ^ 2 + 4 * T.a0 * gN) := Real.sqrt_nonneg _
  unfold MONDTheory.simpleMONDAcceleration
  linarith

/-- The simple-MOND acceleration satisfies the quadratic `a² = g_N a + a₀ g_N`. -/
lemma MONDTheory.simpleMONDAcceleration_sq (T : MONDTheory) (ha0 : 0 ≤ T.a0) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.simpleMONDAcceleration gN ^ 2 =
      gN * T.simpleMONDAcceleration gN + T.a0 * gN := by
  have hsq : 0 ≤ gN ^ 2 + 4 * T.a0 * gN := by positivity
  have hroot := Real.sq_sqrt hsq
  unfold MONDTheory.simpleMONDAcceleration
  nlinarith [hroot]

/-- The simple-MOND acceleration satisfies the MOND relation with the simple interpolating
function for positive `a₀` and nonnegative Newtonian acceleration. -/
lemma MONDTheory.simpleMONDAcceleration_relation (T : MONDTheory) (ha0 : 0 < T.a0) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.Relation simpleMu (T.simpleMONDAcceleration gN) gN := by
  have hsq := T.simpleMONDAcceleration_sq ha0.le hgN
  have hnonneg := T.simpleMONDAcceleration_nonneg ha0.le hgN
  have ha0ne : T.a0 ≠ 0 := ha0.ne'
  have hden : T.a0 + T.simpleMONDAcceleration gN ≠ 0 := by linarith
  have hmu : simpleMu (T.simpleMONDAcceleration gN / T.a0) =
      T.simpleMONDAcceleration gN / (T.a0 + T.simpleMONDAcceleration gN) := by
    simp only [simpleMu]
    field_simp [ha0ne, hden]
  rw [MONDTheory.Relation, hmu]
  field_simp [hden]
  nlinarith [hsq]

/-!

## E. Bridge to Physlib Newtonian gravity

Comparing `newtonianAcceleration` with the Euclidean norm of Physlib's pairwise classical gravity
acceleration identifies the scalar input `g_N` of the MOND law with Physlib's reference-frame force.

-/

open scoped Classical in
/-- In Physlib's classical reference frame, the norm of `pairGravityAcceleration` between
non-coincident particles equals `newtonianAcceleration`. -/
lemma norm_pairGravityAcceleration_eq_newtonianAcceleration {d : ℕ}
    {frame : ClassicalMechanics.ReferenceFrame d}
    (G : GravitationalConstant) (particles : Multiset frame.Particle)
    (source target : particles.ToType) (t : ℝ)
    (hne : source.1.pos t ≠ target.1.pos t) :
    ‖ClassicalMechanics.ReferenceFrame.pairGravityAcceleration G.val particles source target t‖ =
      newtonianAcceleration G source.1.mass.val ‖source.1.pos t - target.1.pos t‖ := by
  simp only [ClassicalMechanics.ReferenceFrame.pairGravityAcceleration, newtonianAcceleration,
    norm_smul, Real.norm_eq_abs]
  have hG : 0 < G.val := G.pos
  have hr : 0 < ‖source.1.pos t - target.1.pos t‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hm : 0 ≤ source.1.mass.val := le_of_lt source.1.mass.property
  have hnum : 0 ≤ G.val * source.1.mass.val / ‖source.1.pos t - target.1.pos t‖ ^ 3 := by
    positivity
  rw [abs_of_nonneg hnum]
  have hne0 : ‖source.1.pos t - target.1.pos t‖ ≠ 0 := hr.ne'
  field_simp [hne0]

/-!

## F. Standard-MOND acceleration solution

For the shared standard interpolating function `standardMu (x) = x / √(1 + x²)`, the MOND relation
`μ(a / a₀) a = g_N` reduces to the quartic `a⁴ = g_N² (a₀² + a²)`, whose nonnegative root is
`a = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`.

-/

/-- Explicit standard-MOND acceleration solving `standardMu (a / T.a0) * a = g_N`: the
nonnegative root `√((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`. -/
noncomputable def MONDTheory.standardMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  Real.sqrt ((gN ^ 2 + Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * T.a0 ^ 2)) / 2)

/-- For any `a₀` and `g_N`, the standard-MOND acceleration is nonnegative. -/
lemma MONDTheory.standardMONDAcceleration_nonneg (T : MONDTheory) (gN : ℝ) :
    0 ≤ T.standardMONDAcceleration gN :=
  Real.sqrt_nonneg _

/-- The square of the standard-MOND acceleration is
`(g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2`. -/
lemma MONDTheory.standardMONDAcceleration_sq (T : MONDTheory) (gN : ℝ) :
    T.standardMONDAcceleration gN ^ 2 =
      (gN ^ 2 + Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * T.a0 ^ 2)) / 2 := by
  unfold MONDTheory.standardMONDAcceleration
  rw [Real.sq_sqrt]
  positivity

/-- The standard-MOND acceleration satisfies the quartic
`a⁴ = g_N² (a₀² + a²)`. -/
lemma MONDTheory.standardMONDAcceleration_fourth (T : MONDTheory) (gN : ℝ) :
    T.standardMONDAcceleration gN ^ 4 =
      gN ^ 2 * (T.a0 ^ 2 + T.standardMONDAcceleration gN ^ 2) := by
  have hsq := T.standardMONDAcceleration_sq gN
  have hroot : Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * T.a0 ^ 2) ^ 2 =
      gN ^ 4 + 4 * gN ^ 2 * T.a0 ^ 2 := Real.sq_sqrt (by positivity)
  rw [show T.standardMONDAcceleration gN ^ 4 =
      (T.standardMONDAcceleration gN ^ 2) ^ 2 by ring, hsq]
  nlinarith [hroot]

/-- The squared standard-MOND acceleration equals `g_N √(a₀² + a²)`. -/
lemma MONDTheory.standardMONDAcceleration_sq_eq_mul_sqrt (T : MONDTheory) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.standardMONDAcceleration gN ^ 2 =
      gN * Real.sqrt (T.a0 ^ 2 + T.standardMONDAcceleration gN ^ 2) := by
  have hfourth := T.standardMONDAcceleration_fourth gN
  have htake : Real.sqrt ((T.standardMONDAcceleration gN ^ 2) ^ 2) =
      Real.sqrt (gN ^ 2 * (T.a0 ^ 2 + T.standardMONDAcceleration gN ^ 2)) := by
    rw [show (T.standardMONDAcceleration gN ^ 2) ^ 2 =
      T.standardMONDAcceleration gN ^ 4 by ring, hfourth]
  rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg gN), Real.sqrt_sq hgN] at htake
  exact htake

/-- The standard-MOND acceleration satisfies the MOND relation with the shared standard
interpolating function for positive `a₀` and nonnegative Newtonian acceleration. -/
lemma MONDTheory.standardMONDAcceleration_relation (T : MONDTheory) (ha0 : 0 < T.a0)
    {gN : ℝ} (hgN : 0 ≤ gN) :
    T.Relation standardMu (T.standardMONDAcceleration gN) gN := by
  set g := T.standardMONDAcceleration gN
  have hsq := T.standardMONDAcceleration_sq_eq_mul_sqrt (gN := gN) hgN
  have hsqrtpos : 0 < Real.sqrt (T.a0 ^ 2 + g ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 < T.a0 ^ 2 := by positivity
    nlinarith [sq_nonneg g]
  have hmu : standardMu (g / T.a0) * g =
      g ^ 2 / Real.sqrt (T.a0 ^ 2 + g ^ 2) := by
    have hrewrite : (1 : ℝ) + (g / T.a0) ^ 2 = (T.a0 ^ 2 + g ^ 2) / T.a0 ^ 2 := by
      field_simp [ha0.ne']
    have hsqrt : Real.sqrt (1 + (g / T.a0) ^ 2) =
        Real.sqrt (T.a0 ^ 2 + g ^ 2) / T.a0 := by
      rw [hrewrite, Real.sqrt_div (by positivity : 0 ≤ T.a0 ^ 2 + g ^ 2),
        Real.sqrt_sq ha0.le]
    simp only [standardMu]
    rw [hsqrt]
    field_simp [ha0.ne', hsqrtpos.ne']
  calc
    standardMu (g / T.a0) * g = g ^ 2 / Real.sqrt (T.a0 ^ 2 + g ^ 2) := hmu
    _ = gN := by
      rw [div_eq_iff hsqrtpos.ne']
      exact hsq

/-- For positive `a₀` and `g_N`, the standard-MOND acceleration is positive. -/
lemma MONDTheory.standardMONDAcceleration_pos (T : MONDTheory) (ha0 : 0 < T.a0) {gN : ℝ}
    (hgN : 0 < gN) : 0 < T.standardMONDAcceleration gN := by
  rcases lt_or_eq_of_le (T.standardMONDAcceleration_nonneg gN) with h | h
  · exact h
  · exfalso
    have hrel := T.standardMONDAcceleration_relation ha0 hgN.le
    rw [← h] at hrel
    simp only [MONDTheory.Relation, zero_div, standardMu_zero, zero_mul] at hrel
    linarith

/-- The standard-MOND acceleration is at least the Newtonian acceleration. -/
lemma MONDTheory.standardMONDAcceleration_ge_newtonian (T : MONDTheory) (ha0 : 0 < T.a0)
    {gN : ℝ} (hgN : 0 ≤ gN) : gN ≤ T.standardMONDAcceleration gN := by
  rcases eq_or_lt_of_le hgN with h | h
  · rw [← h]
    simp [MONDTheory.standardMONDAcceleration]
  · have hgpos := T.standardMONDAcceleration_pos ha0 h
    have hrel := T.standardMONDAcceleration_relation ha0 hgN
    have hmu := (standardMu_bounds (div_pos hgpos ha0)).2
    calc
      gN = standardMu (T.standardMONDAcceleration gN / T.a0) *
          T.standardMONDAcceleration gN := hrel.symm
      _ ≤ T.standardMONDAcceleration gN := by
        simpa using (mul_lt_mul_of_pos_right hmu hgpos).le

/-- Deep-MOND lower bound for the standard-MOND acceleration: `a₀ g_N ≤ a²`. -/
lemma MONDTheory.standardMONDAcceleration_deep_bound (T : MONDTheory) (ha0 : 0 ≤ T.a0)
    {gN : ℝ} (hgN : 0 ≤ gN) : T.a0 * gN ≤ T.standardMONDAcceleration gN ^ 2 := by
  rw [T.standardMONDAcceleration_sq_eq_mul_sqrt hgN]
  have hle : T.a0 ≤ Real.sqrt (T.a0 ^ 2 + T.standardMONDAcceleration gN ^ 2) := by
    rw [Real.le_sqrt ha0 (by positivity)]
    nlinarith [sq_nonneg (T.standardMONDAcceleration gN)]
  calc
    T.a0 * gN = gN * T.a0 := by ring
    _ ≤ gN * Real.sqrt (T.a0 ^ 2 + T.standardMONDAcceleration gN ^ 2) :=
        mul_le_mul_of_nonneg_left hle hgN

/-- The standard-MOND circular-speed relation: `v² μ(a / a₀) = G M / r` with
`a = standardMONDAcceleration (newtonianAcceleration G M r)`. -/
lemma MONDTheory.standardMOND_rotation_curve (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) (ha0 : 0 < T.a0) (hGM : 0 ≤ (G : ℝ) * M) (hr : r ≠ 0) :
    circularSpeedSq (T.standardMONDAcceleration (newtonianAcceleration G M r)) r *
        standardMu (T.standardMONDAcceleration (newtonianAcceleration G M r) / T.a0) =
      (G : ℝ) * M / r := by
  apply T.rotation_curve_relation G M r
  · exact hr
  · simpa only [newtonianAcceleration] using
      T.standardMONDAcceleration_relation ha0 (div_nonneg hGM (sq_nonneg r))

/-!

## G. Standard-MOND point mass and transition scale

The standard-MOND point-mass field is `standardMONDAcceleration (G M / r²)`. At the transition
radius `r_M = √(G M / a₀)`, where the Newtonian acceleration equals `a₀`, the Newtonian circular
speed already obeys the baryonic Tully–Fisher relation `v⁴ = G M a₀`, matching the deep-MOND
rotation speed.

-/

/-- The explicit standard-MOND point-mass field `standardMONDAcceleration (G M / r²)`. -/
noncomputable def MONDTheory.standardPointMassField (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) : ℝ :=
  T.standardMONDAcceleration (newtonianAcceleration G M r)

/-- The standard-MOND point-mass field satisfies the MOND relation with the shared standard
interpolating function and Newtonian source `G M / r²`. -/
lemma MONDTheory.standardPointMassField_relation (T : MONDTheory)
    (G : GravitationalConstant) (M r : ℝ) (ha0 : 0 < T.a0) (hM : 0 ≤ M) (_hr : r ≠ 0) :
    T.Relation standardMu (T.standardPointMassField G M r) (newtonianAcceleration G M r) := by
  unfold MONDTheory.standardPointMassField
  apply T.standardMONDAcceleration_relation ha0
  exact div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (sq_nonneg r)

/-- The enclosed spherical flux of the standard-MOND point-mass field is constant and equals
`G M`. -/
lemma MONDTheory.standardPointMassField_flux (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) (ha0 : 0 < T.a0) (hM : 0 ≤ M) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (T.standardPointMassField G M r / T.a0) *
      T.standardPointMassField G M r) = (G : ℝ) * M := by
  have hrel := T.standardPointMassField_relation G M r ha0 hM hr
  have hfield : standardMu (T.standardPointMassField G M r / T.a0) *
      T.standardPointMassField G M r = (G : ℝ) * M / r ^ 2 := by
    simpa [MONDTheory.Relation, newtonianAcceleration] using hrel
  rw [hfield]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- The MOND transition radius `r_M = √(G M / a₀)`, where the Newtonian acceleration `G M / r²`
equals the MOND acceleration scale `a₀`. -/
noncomputable def MONDTheory.transitionRadius (T : MONDTheory) (G : GravitationalConstant)
    (M : ℝ) : ℝ :=
  Real.sqrt ((G : ℝ) * M / T.a0)

/-- For positive `M`, the transition radius is positive. -/
lemma MONDTheory.transitionRadius_pos (T : MONDTheory) (G : GravitationalConstant) (M : ℝ)
    (ha0 : 0 < T.a0) (hM : 0 < M) : 0 < T.transitionRadius G M := by
  unfold MONDTheory.transitionRadius
  exact Real.sqrt_pos.mpr (div_pos (mul_pos G.pos hM) ha0)

/-- The square of the transition radius is `G M / a₀`. -/
lemma MONDTheory.transitionRadius_sq (T : MONDTheory) (G : GravitationalConstant) (M : ℝ)
    (ha0 : 0 < T.a0) (hM : 0 ≤ M) :
    T.transitionRadius G M ^ 2 = (G : ℝ) * M / T.a0 := by
  unfold MONDTheory.transitionRadius
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (le_of_lt ha0))

/-- At the transition radius the Newtonian acceleration equals the MOND acceleration scale `a₀`. -/
lemma MONDTheory.newtonianAcceleration_transitionRadius (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ) (ha0 : 0 < T.a0) (hM : 0 < M) :
    newtonianAcceleration G M (T.transitionRadius G M) = T.a0 := by
  unfold newtonianAcceleration
  rw [T.transitionRadius_sq G M ha0 hM.le]
  have hGM : (G : ℝ) * M ≠ 0 := mul_ne_zero G.pos.ne' hM.ne'
  field_simp [ha0.ne', hGM]

/-- The circular speed squared at the transition radius:
`v² = a₀ r_M = √(G M a₀)`. -/
lemma MONDTheory.transition_circularSpeedSq (T : MONDTheory) (G : GravitationalConstant)
    (M : ℝ) (ha0 : 0 < T.a0) (hM : 0 < M) :
    circularSpeedSq (newtonianAcceleration G M (T.transitionRadius G M))
        (T.transitionRadius G M) =
      Real.sqrt ((G : ℝ) * M * T.a0) := by
  rw [T.newtonianAcceleration_transitionRadius G M ha0 hM]
  unfold circularSpeedSq MONDTheory.transitionRadius
  calc
    T.a0 * Real.sqrt ((G : ℝ) * M / T.a0)
        = Real.sqrt (T.a0 ^ 2) * Real.sqrt ((G : ℝ) * M / T.a0) := by
            rw [Real.sqrt_sq ha0.le]
    _ = Real.sqrt (T.a0 ^ 2 * ((G : ℝ) * M / T.a0)) := by
            rw [← Real.sqrt_mul (sq_nonneg T.a0)]
    _ = Real.sqrt ((G : ℝ) * M * T.a0) := by
            congr 1
            field_simp [ha0.ne']

/-- At the transition radius the circular speed already obeys the baryonic Tully–Fisher
relation `v⁴ = G M a₀`. -/
lemma MONDTheory.transition_circularSpeedSq_fourth (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ) (ha0 : 0 < T.a0) (hM : 0 < M) :
    (circularSpeedSq (newtonianAcceleration G M (T.transitionRadius G M))
        (T.transitionRadius G M)) ^ 2 = (G : ℝ) * M * T.a0 := by
  rw [T.transition_circularSpeedSq G M ha0 hM]
  exact Real.sq_sqrt (mul_nonneg (mul_nonneg (le_of_lt G.pos) hM.le) ha0.le)

/-!

## H. Extended spherical sources

For a spherically symmetric source with enclosed mass `M(r)`, the Newtonian acceleration is
`G M(r) / r²`. The standard-MOND field satisfies the same interpolating relation and enclosed-flux
identity as the point-mass case, and in the deep-MOND regime its circular speed is
`v² = √(G M(r) a₀)`.

-/

/-- Newtonian acceleration `G M(r) / r²` of an extended spherical source with enclosed mass
`M(r)`. -/
noncomputable def sphericalNewtonianAcceleration (G : GravitationalConstant)
    (M : ℝ → ℝ) (r : ℝ) : ℝ :=
  (G : ℝ) * M r / r ^ 2

/-- The standard-MOND field of an extended spherical source:
`standardMONDAcceleration (G M(r) / r²)`. -/
noncomputable def MONDTheory.standardSphericalField (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) : ℝ :=
  T.standardMONDAcceleration (sphericalNewtonianAcceleration G M r)

/-- The standard-MOND field of an extended spherical source satisfies the MOND relation with
Newtonian source `G M(r) / r²`. -/
lemma MONDTheory.standardSphericalField_relation (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0)
    (hM : 0 ≤ M r) (_hr : r ≠ 0) :
    T.Relation standardMu (T.standardSphericalField G M r)
      (sphericalNewtonianAcceleration G M r) := by
  unfold MONDTheory.standardSphericalField
  apply T.standardMONDAcceleration_relation ha0
  exact div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (sq_nonneg r)

/-- The enclosed spherical flux of the extended-source standard-MOND field is `r² μ(g / a₀) g =
G M(r)`. -/
lemma MONDTheory.standardSphericalField_flux (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0)
    (hM : 0 ≤ M r) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (T.standardSphericalField G M r / T.a0) *
      T.standardSphericalField G M r) = (G : ℝ) * M r := by
  have hrel := T.standardSphericalField_relation G M r ha0 hM hr
  have hfield : standardMu (T.standardSphericalField G M r / T.a0) *
      T.standardSphericalField G M r = sphericalNewtonianAcceleration G M r := by
    simpa [MONDTheory.Relation] using hrel
  rw [hfield]
  unfold sphericalNewtonianAcceleration
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- Deep-MOND circular speed squared of an extended spherical source: `v² = √(G M(r) a₀)`. -/
lemma MONDTheory.spherical_deepMOND_circularSpeedSq (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0)
    (hM : 0 ≤ M r) (hr : 0 < r) :
    circularSpeedSq (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r =
      Real.sqrt ((G : ℝ) * M r * T.a0) := by
  have hgN : 0 ≤ (G : ℝ) * M r / r ^ 2 :=
    div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (sq_nonneg r)
  have hvnonneg : 0 ≤ circularSpeedSq
      (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r := by
    unfold circularSpeedSq
    exact mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hflat : (circularSpeedSq
      (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r) ^ 2 =
      (G : ℝ) * M r * T.a0 := by
    simpa [circularSpeedSq, sphericalNewtonianAcceleration, newtonianAcceleration,
      mul_assoc, mul_left_comm, mul_comm] using
      T.flat_rotation G (M r) r hr.ne' (mul_nonneg ha0.le hgN)
  rw [← hflat, Real.sqrt_sq hvnonneg]

end MOND

end GeneralRelativity.Modified
