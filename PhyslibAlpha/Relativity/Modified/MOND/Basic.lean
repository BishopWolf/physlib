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
public import Physlib.Units.WithDim.Basic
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

The MOND relation, flat rotation curves, and the bridge to classical Newtonian gravity.

## i. Overview

Milgrom's MOND relates the true acceleration `a` to the Newtonian gravitational acceleration
`g_N = G M / r²` by `μ(a / a₀) a = g_N`. Here `a₀` is a universal acceleration scale and `μ` is
an interpolating function. The function obeys `μ(x) → 1` for `x ≫ 1` and `μ(x) ~ x` for
`x ≪ 1`.

This module defines `MONDTheory`, the Newtonian limit (`μ = 1`), and the deep-MOND regime. In the
deep-MOND regime `a = √(a₀ g_N)` and rotation curves are flat with constant `v⁴ = G M a₀`. The
module also records the circular-speed relations and the bridge to Physlib's classical Newtonian
acceleration.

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
- `norm_pairGravityAcceleration_eq_newtonianAcceleration` : agreement with Physlib's classical
  `pairGravityAcceleration`.
- `MONDRelation`, `NewtonianAccelerationLaw` : dimension-tagged MOND and Newtonian acceleration
  laws.
- `mondRelation_isDimensionallyCorrect`, `newtonianAccelerationLaw_isDimensionallyCorrect` :
  invariance of both laws under changes of units.

## iii. Table of contents

- A. The MOND relation and flat rotation curves
- B. Rotation curves
- C. Bridge to Physlib Newtonian gravity
- D. Dimensional correctness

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

open Dimension
open GeneralRelativity.Modified.Common

/-!

## A. The MOND relation and flat rotation curves

At accelerations below `a₀`, the deep-MOND acceleration replaces Keplerian orbital decay with
asymptotically flat circular speeds satisfying `v⁴ = G M a₀`.

-/

/-- Milgrom's Modified Newtonian Dynamics (MOND) theory parameterized by the universal
acceleration scale `a₀`. -/
structure MONDTheory where
  /-- Critical transition acceleration scale `a₀`, of dimension `L T⁻²`. -/
  a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ

/-- Newtonian gravitational acceleration `G.val M / r²` of a point mass `M`. -/
noncomputable def newtonianAcceleration (G : GravitationalConstant) (M r : ℝ) : ℝ :=
  G.val * M / r ^ 2

/-- Evaluation of the Newtonian acceleration. -/
lemma newtonianAcceleration_eq (G : GravitationalConstant) (M r : ℝ) :
    newtonianAcceleration G M r = G.val * M / r ^ 2 := rfl

/-- Deep-MOND acceleration `√(a₀ g_N)` for a `MONDTheory`, solving `μ(a / a₀) a = g_N` when
`μ(x) = x`. -/
noncomputable def MONDTheory.deepMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  Real.sqrt (T.a0.val * gN)

/-- Evaluation of the deep-MOND acceleration. -/
lemma MONDTheory.deepMONDAcceleration_eq (T : MONDTheory) (gN : ℝ) :
    T.deepMONDAcceleration gN = Real.sqrt (T.a0.val * gN) := rfl

/-- The MOND interpolating relation `μ(a / a₀) a = g_N` for a `MONDTheory`. -/
def MONDTheory.Relation (T : MONDTheory) (μ : ℝ → ℝ) (a gN : ℝ) : Prop :=
  μ (a / T.a0.val) * a = gN

/-- Newtonian limit: where the interpolating function saturates at `1`, MOND reproduces
Newtonian acceleration `a = g_N`. -/
lemma MONDTheory.newtonian_limit (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (hμ : μ (a / T.a0.val) = 1) (h : T.Relation μ a gN) : a = gN := by
  simpa [MONDTheory.Relation, hμ] using h

/-- The square of the deep-MOND acceleration is `a² = a₀ g_N`. -/
lemma MONDTheory.deepMONDAcceleration_sq (T : MONDTheory) {gN : ℝ} (h : 0 ≤ T.a0.val * gN) :
    T.deepMONDAcceleration gN ^ 2 = T.a0.val * gN := by
  simp [MONDTheory.deepMONDAcceleration, Real.sq_sqrt h]

/-- Flat rotation curves from MOND: with `v² = a r` and the deep-MOND acceleration law,
`v⁴ = G M a₀` (the baryonic Tully–Fisher relation), independent of radius `r`. -/
lemma MONDTheory.flat_rotation (T : MONDTheory) (G : GravitationalConstant) (M r : ℝ)
    (hr : r ≠ 0) (h : 0 ≤ T.a0.val * (G.val * M / r ^ 2)) :
    (T.deepMONDAcceleration (newtonianAcceleration G M r) * r) ^ 2 = G.val * M * T.a0.val := by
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
    (ha : 0 ≤ a) (hμ : μ (a / T.a0.val) ≤ 1) (h : T.Relation μ a gN) : gN ≤ a := by
  calc
    gN = μ (a / T.a0.val) * a := h.symm
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right hμ ha
    _ = a := one_mul a

/-- If the interpolating function does not exceed the identity and `a` is nonnegative, the
interpolated acceleration is at least the deep-MOND acceleration `√(a₀ g_N)`. -/
lemma MONDTheory.deepMOND_le_acceleration (T : MONDTheory) (μ : ℝ → ℝ) {a gN : ℝ}
    (ha : 0 ≤ a) (ha0 : 0 < T.a0.val) (hμ : μ (a / T.a0.val) ≤ a / T.a0.val)
    (h : T.Relation μ a gN) :
    T.deepMONDAcceleration gN ≤ a := by
  have hstep : gN ≤ (a / T.a0.val) * a := by
    rw [← h]
    exact mul_le_mul_of_nonneg_right hμ ha
  have hsq : T.a0.val * gN ≤ a ^ 2 := by
    calc
      T.a0.val * gN ≤ T.a0.val * ((a / T.a0.val) * a) := mul_le_mul_of_nonneg_left hstep ha0.le
      _ = a ^ 2 := by
        field_simp [ha0.ne']
  rw [MONDTheory.deepMONDAcceleration, Real.sqrt_le_left ha]
  exact hsq

/-- The deep-MOND acceleration satisfies the MOND relation with the identity interpolating
function, for positive `a₀` and nonnegative Newtonian acceleration. -/
lemma MONDTheory.deepMOND_relation (T : MONDTheory) (ha0 : 0 < T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.Relation (fun x => x) (T.deepMONDAcceleration gN) gN := by
  have hprod : 0 ≤ T.a0.val * gN := mul_nonneg ha0.le hgN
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

/-- Evaluation of the squared circular speed. -/
lemma circularSpeedSq_eq (a r : ℝ) : circularSpeedSq a r = a * r := rfl

/-- Rotation-curve relation for an arbitrary interpolating function: if the centripetal
acceleration `a` satisfies `μ(a / a₀) a = g_N` at radius `r`, then
`v² μ(a / a₀) = G M / r` with `v² = a r`. -/
lemma MONDTheory.rotation_curve_relation (T : MONDTheory) (G : GravitationalConstant)
    (M r a : ℝ) (μ : ℝ → ℝ) (hr : r ≠ 0)
    (h : T.Relation μ a (newtonianAcceleration G M r)) :
    circularSpeedSq a r * μ (a / T.a0.val) = G.val * M / r := by
  calc
    circularSpeedSq a r * μ (a / T.a0.val) = (μ (a / T.a0.val) * a) * r := by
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
    (M r a : ℝ) (μ : ℝ → ℝ) (hr : r ≠ 0) (hμ : μ (a / T.a0.val) = 1)
    (h : T.Relation μ a (newtonianAcceleration G M r)) :
    circularSpeedSq a r = G.val * M / r := by
  rw [circularSpeedSq, T.newtonian_limit μ hμ h]
  exact newtonian_circularSpeedSq G M r hr

/-- The deep-MOND rotation speed squared is independent of radius: two nonzero radii with
nonnegative `a₀ g_N` give the same `v⁴`. -/
lemma MONDTheory.flat_rotation_sq_eq (T : MONDTheory) (G : GravitationalConstant) (M r₁ r₂ : ℝ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h₁ : 0 ≤ T.a0.val * (newtonianAcceleration G M r₁))
    (h₂ : 0 ≤ T.a0.val * (newtonianAcceleration G M r₂)) :
    (circularSpeedSq (T.deepMONDAcceleration (newtonianAcceleration G M r₁)) r₁) ^ 2 =
      (circularSpeedSq (T.deepMONDAcceleration (newtonianAcceleration G M r₂)) r₂) ^ 2 := by
  rw [circularSpeedSq, circularSpeedSq, T.flat_rotation G M r₁ hr₁ h₁,
    T.flat_rotation G M r₂ hr₂ h₂]

/-!

## C. Bridge to Physlib Newtonian gravity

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

## D. Dimensional correctness

The MOND relation and the Newtonian acceleration law, stated on quantities carrying their
physical dimensions, are invariant under every change of units.

-/

open UnitDependent LTMCTUnitChoices

/-- The MOND relation `μ(a / a₀) a = g_N` on dimension-tagged acceleration `a`, acceleration
scale `a₀` and Newtonian acceleration `g_N`. -/
def MONDRelation (μ : ℝ → ℝ)
    (a a0 gN : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  μ (a.val / a0.val) * a.val = gN.val

/-- The MOND relation is dimensionally correct: it holds in one system of units if and only if it
holds in every system of units. -/
lemma mondRelation_isDimensionallyCorrect (μ : ℝ → ℝ) :
    IsDimensionallyCorrect (MONDRelation μ) := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, MONDRelation,
    WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  intro u1 u2 a a0 gN
  have hs : (↑((u2.dimScale u1) (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹)) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (dimScale_ne_zero u2 u1 _)
  apply propext
  constructor <;> intro h
  · field_simp [hs] at h ⊢
    simpa using h
  · field_simp [hs] at h ⊢
    simpa using h

/-- The Newtonian acceleration law `g_N = G M / r²` on dimension-tagged acceleration `g_N`,
gravitational constant `G`, source mass `M` and distance `r`. -/
noncomputable def NewtonianAccelerationLaw
    (G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (M : WithDim M𝓭 ℝ) (r : WithDim L𝓭 ℝ)
    (gN : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  gN = WithDim.cast (G * M / (r * r))

/-- The Newtonian acceleration law is dimensionally correct: it holds in one system of units if
and only if it holds in every system of units. -/
lemma newtonianAccelerationLaw_isDimensionallyCorrect :
    IsDimensionallyCorrect NewtonianAccelerationLaw := by
  simp only [isDimensionallyCorrect_fun_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, funext_iff, NewtonianAccelerationLaw,
    WithDim.div_scaleUnit, WithDim.cast_scaleUnit, DMul.hMul_scaleUnit]
  intro u1 u2 G M r gN
  exact propext (scaleUnit_injective u2 u1 gN _)

end MOND

end GeneralRelativity.Modified
