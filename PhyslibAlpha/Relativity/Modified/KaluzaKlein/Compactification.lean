/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Kaluza–Klein circle radius and charge quantization

Compactification of the fifth Kaluza–Klein coordinate on a circle, the dilaton-dependent proper
radius and circumference, the massive momentum-mode tower, and the quantization of
Kaluza–Klein electric charge.

## i. Overview

The fifth coordinate is compactified on a circle `x^4 ~ x^4 + 2π R` of coordinate radius `R > 0`.
Because the five-dimensional metric has `G_{44} = φ²`, the dilaton gives the compact circle the
proper radius `|φ| R` and proper circumference `2π |φ| R`. A field with integer momentum quantum
number `n` along the circle has phase `e^{i q x^4}` with charge `q = n / R` and four-dimensional
mass `m_n = |n| / (|φ| R)`. Single-valuedness of the phase under the circle identification holds
exactly when the charge is an integer multiple of `1 / R`, so the Kaluza–Klein `U(1)` charge is
quantized. For positive dilaton the magnitude of the charge-to-mass ratio of every nonzero mode is
`φ`, independent of `n` and `R`. A string-like mode wrapping the compact circle `w` times has
winding mass `m_w = |w| |φ| R` in units where the Regge slope is `α' = 1`, and the product of a
momentum-mode mass and a winding-mode mass is independent of `φ` and `R`. The winding charge
`q_w = w φ² R` is quantized in integer multiples of `φ² R`, the combined momentum–winding mass is
`m_{n,w} = √(m_n² + m_w²)`, and T-duality at fixed dilaton exchanges the momentum and winding
towers. The dimensionless mode generating function `G(q) = ∑_{n ∈ ℤ} q^{|n|}` has closed form
`(1 + q)/(1 - q)` for `|q| < 1`; substituting `q = e^{-β / ρ}` or `q = e^{-β ρ}` gives the
momentum and winding thermal partition functions, which are exchanged by T-duality.

## ii. Key results

- `KaluzaKleinCircle`, `KaluzaKleinCircle.circumference`,
  `KaluzaKleinCircle.properRadius`, `KaluzaKleinCircle.properCircumference` : compact circle
  geometry and its dilaton-dependent proper radius.
- `KaluzaKleinCircle.properRadiusOf_sq` : the proper radius is fixed by `G_{44} = φ²`.
- `KaluzaKleinCircle.charge`, `KaluzaKleinCircle.unitCharge`,
  `KaluzaKleinCircle.chargePhase_periodic_iff` : charge quantization from single-valuedness of
  the circle phase.
- `KaluzaKleinCircle.modeMass`, `KaluzaKleinCircle.modePhase_periodic`,
  `KaluzaKleinCircle.modeMass_one` : the momentum-mode mass tower and its mass gap.
- `KaluzaKleinCircle.abs_charge_eq_modeMass_mul_abs_dilaton`,
  `KaluzaKleinCircle.abs_charge_div_modeMass` : charge-to-mass ratio of the Kaluza–Klein tower.
- `KaluzaKleinCircle.windingMass`, `KaluzaKleinCircle.windingMass_one` : winding-mode mass tower
  and its mass gap.
- `KaluzaKleinCircle.modeMass_mul_windingMass` : radius- and dilaton-independent product of
  momentum and winding masses.
- `KaluzaKleinCircle.windingCharge`, `KaluzaKleinCircle.windingCharge_injective` : quantized
  winding-charge lattice.
- `KaluzaKleinCircle.combinedMassSquared`, `KaluzaKleinCircle.combinedMass` : combined
  momentum–winding mass spectrum.
- `KaluzaKleinCircle.dualRadius`, `KaluzaKleinCircle.dualCircle`,
  `KaluzaKleinCircle.dualCircle_dualCircle_radius` : T-dual compactification circle.
- `KaluzaKleinCircle.dualCircle_modeMass`, `KaluzaKleinCircle.dualCircle_windingMass`,
  `KaluzaKleinCircle.dualCircle_charge` : T-duality exchange of momentum, winding, and charge.
- `modeGeneratingFunction`, `modeGeneratingFunction_eq` : closed form and convergence of the
  integer mode-level generating function.
- `KaluzaKleinCircle.momentumPartitionFunction`,
  `KaluzaKleinCircle.windingPartitionFunction` : thermal partition functions of the momentum
  and winding towers, with summability and closed-form generating-function identities.
- `KaluzaKleinCircle.dualCircle_momentumPartitionFunction`,
  `KaluzaKleinCircle.dualCircle_windingGeneratingFunction` : T-duality exchange of momentum and
  winding partition and generating functions.

## iii. Table of contents

- A. Compact circle geometry
- B. Momentum modes and charge quantization
- C. Winding modes
- D. Winding-charge quantization and combined mass spectrum
- E. T-duality
- F. Mode generating and partition functions

## iv. References

* Theodor Kaluza, *Zum Unitätsproblem der Physik*, *Sitzungsberichte der Preußischen Akademie der
  Wissenschaften zu Berlin, Mathematisch-Physikalische Klasse* (1921), pp. 966-972.
  [ref: Kaluza1921]
* Oskar Klein, *Quantentheorie und fünfdimensionale Relativitätstheorie*, *Zeitschrift für Physik*
  37, pp. 895-906 (1926), Sec. 1-2. [ref: Klein1926]
* Oskar Klein, *The Atomicity of Electricity as a Quantum Theory Law*, *Nature* 118, p. 516 (1926).
  [ref: Klein1926Nature]
* J. M. Overduin and P. S. Wesson, *Kaluza-Klein Gravity*, *Physics Reports* 283, pp. 303-380
  (1997), Sec. 2.3 (https://arxiv.org/pdf/gr-qc/9805018#page=11). [ref: OverduinWesson1997]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace KaluzaKlein

/-!

## A. Compact circle geometry

The fifth coordinate is periodic with coordinate circumference `2π R`; multiplication of the
fifth metric component by `φ²` converts it into the proper radius `|φ| R`.

-/

/-- Compactification of the Kaluza–Klein fifth coordinate on a circle
`x^4 ~ x^4 + 2π R` of coordinate radius `R > 0`. -/
structure KaluzaKleinCircle where
  /-- Coordinate radius `R` of the compact fifth circle. -/
  radius : ℝ
  /-- Positivity of the compactification radius. -/
  radius_pos : 0 < radius

namespace KaluzaKleinCircle

/-- Coordinate circumference `2π R` of the compact fifth circle. -/
noncomputable def circumference (C : KaluzaKleinCircle) : ℝ :=
  2 * Real.pi * C.radius

/-- The coordinate circumference of the compact circle is positive. -/
lemma circumference_pos (C : KaluzaKleinCircle) : 0 < C.circumference := by
  unfold circumference
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) C.radius_pos

/-- Proper radius `|φ| R` of the compact circle for dilaton `φ`. -/
def properRadius (C : KaluzaKleinCircle) (φ : ℝ) : ℝ :=
  |φ| * C.radius

/-- The proper radius is positive whenever the dilaton does not vanish. -/
lemma properRadius_pos (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) :
    0 < C.properRadius φ :=
  mul_pos (abs_pos.mpr hφ) C.radius_pos

/-- Proper circumference `2π |φ| R` of the compact circle. -/
noncomputable def properCircumference (C : KaluzaKleinCircle) (φ : ℝ) : ℝ :=
  |φ| * C.circumference

/-- The proper circumference is `2π` times the proper radius. -/
lemma properCircumference_eq_two_pi_mul_properRadius (C : KaluzaKleinCircle) (φ : ℝ) :
    C.properCircumference φ = 2 * Real.pi * C.properRadius φ := by
  unfold properCircumference properRadius circumference
  ring

/-- Proper radius of the compact circle of a Kaluza–Klein configuration, `|D.φ| R`. -/
def properRadiusOf (C : KaluzaKleinCircle) (D : KaluzaKleinData) : ℝ :=
  C.properRadius D.φ

/-- The square of the proper radius of a configuration is `G_{44} R²`. -/
lemma properRadiusOf_sq (C : KaluzaKleinCircle) (D : KaluzaKleinData) :
    C.properRadiusOf D ^ 2 = kkMetricComp D circleIndex circleIndex * C.radius ^ 2 := by
  unfold properRadiusOf properRadius
  rw [kkMetricComp_circle_circle, mul_pow, sq_abs]

/-!

## B. Momentum modes and charge quantization

The phase `e^{i q x^4}` is single-valued on the compact circle exactly for charges `q = n / R`,
`n : ℤ`; the momentum modes carry mass `m_n = |n| / (|φ| R)` and dilaton-independent charge
lattice spacing `1 / R`.

-/

/-- Kaluza–Klein electric charge `q_n = n / R` of the momentum mode with integer quantum number
`n` on a circle of coordinate radius `R`. -/
noncomputable def charge (C : KaluzaKleinCircle) (n : ℤ) : ℝ :=
  (n : ℝ) / C.radius

/-- Unit Kaluza–Klein charge `1 / R`, the spacing of the charge lattice. -/
noncomputable def unitCharge (C : KaluzaKleinCircle) : ℝ :=
  1 / C.radius

/-- The unit Kaluza–Klein charge is positive. -/
lemma unitCharge_pos (C : KaluzaKleinCircle) : 0 < C.unitCharge :=
  div_pos zero_lt_one C.radius_pos

/-- Every Kaluza–Klein charge is an integer multiple of the unit charge. -/
lemma charge_eq_int_mul_unitCharge (C : KaluzaKleinCircle) (n : ℤ) :
    C.charge n = (n : ℝ) * C.unitCharge := by
  unfold charge unitCharge
  rw [mul_one_div]

/-- A Kaluza–Klein charge vanishes only for zero quantum number. -/
lemma charge_eq_zero_iff (C : KaluzaKleinCircle) (n : ℤ) :
    C.charge n = 0 ↔ n = 0 := by
  unfold charge
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact_mod_cast h
    · exact absurd h C.radius_pos.ne'
  · intro h
    left
    simp [h]

/-- The Kaluza–Klein charge lattice is discrete: the charge map is injective. -/
lemma charge_injective (C : KaluzaKleinCircle) : Function.Injective C.charge := by
  intro m n h
  unfold charge at h
  have hR : C.radius ≠ 0 := C.radius_pos.ne'
  have hmul := congrArg (fun x : ℝ => x * C.radius) h
  rw [div_mul_cancel₀ _ hR, div_mul_cancel₀ _ hR] at hmul
  exact_mod_cast hmul

/-- The charge of the `n`th mode has magnitude `|n| / R`. -/
lemma abs_charge (C : KaluzaKleinCircle) (n : ℤ) :
    |C.charge n| = |(n : ℝ)| / C.radius := by
  unfold charge
  rw [abs_div, abs_of_pos C.radius_pos]

/-- Charged phase `e^{i q x^4}` of a field with charge `q` on the compact circle. -/
noncomputable def chargePhase (q x4 : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((q * x4 : ℝ) : ℂ))

/-- Phase of the integer momentum mode `n` on the compact circle. -/
noncomputable def modePhase (C : KaluzaKleinCircle) (n : ℤ) (x4 : ℝ) : ℂ :=
  chargePhase (C.charge n) x4

/-- The mode phase is periodic under shifts by one circle circumference. -/
lemma modePhase_periodic (C : KaluzaKleinCircle) (n : ℤ) (x4 : ℝ) :
    C.modePhase n (x4 + C.circumference) = C.modePhase n x4 := by
  unfold modePhase chargePhase charge
  have hreal : ((n : ℝ) / C.radius) * (x4 + C.circumference) =
      ((n : ℝ) / C.radius) * x4 + (n : ℝ) * (2 * Real.pi) := by
    unfold circumference
    field_simp [C.radius_pos.ne']
  rw [hreal]
  have hcast : ((((n : ℝ) / C.radius) * x4 + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      ((((n : ℝ) / C.radius) * x4 : ℝ) : ℂ) +
        (n : ℂ) * (2 * (Real.pi : ℂ)) := by
    push_cast
    ring
  rw [hcast, mul_add, Complex.exp_add]
  have htwo : Complex.exp (Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ)))) = 1 := by
    have harg : Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ))) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [htwo, mul_one]

/-- Charge quantization: the phase of a charge `q` is single-valued under the circle
identification if and only if `q` is an integer multiple of `1 / R`. -/
lemma chargePhase_periodic_iff (C : KaluzaKleinCircle) (q x4 : ℝ) :
    chargePhase q (x4 + C.circumference) = chargePhase q x4 ↔
      ∃ n : ℤ, q = C.charge n := by
  constructor
  · intro h
    unfold chargePhase at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    rcases h with ⟨n, hn⟩
    have hnI : Complex.I * ((q * (x4 + C.circumference) : ℝ) : ℂ) =
        Complex.I * (((q * x4 : ℝ) : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ))) := by
      calc Complex.I * ((q * (x4 + C.circumference) : ℝ) : ℂ)
          = Complex.I * ((q * x4 : ℝ) : ℂ) +
              (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = Complex.I * (((q * x4 : ℝ) : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ))) := by
          ring
    have hcast := mul_left_cancel₀ Complex.I_ne_zero hnI
    have hrealC : ((q * (x4 + C.circumference) : ℝ) : ℂ) =
        ((q * x4 + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hcast]
      push_cast
      ring
    have hreal : q * (x4 + C.circumference) =
        q * x4 + (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective hrealC
    have hqL : q * C.circumference = (n : ℝ) * (2 * Real.pi) := by
      calc q * C.circumference = q * (x4 + C.circumference) - q * x4 := by ring
        _ = (n : ℝ) * (2 * Real.pi) := by linarith
    refine ⟨n, ?_⟩
    unfold charge circumference at hqL
    have hqR : q * C.radius = (n : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by
        have := Real.pi_pos
        linarith
      apply mul_right_cancel₀ h2pi
      calc q * C.radius * (2 * Real.pi) = q * (2 * Real.pi * C.radius) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := hqL
    exact (eq_div_iff C.radius_pos.ne').mpr hqR
  · rintro ⟨n, rfl⟩
    simpa only [modePhase] using C.modePhase_periodic n x4

/-- Four-dimensional mass `m_n = |n| / (|φ| R)` of the `n`th momentum mode for dilaton `φ`. -/
noncomputable def modeMass (C : KaluzaKleinCircle) (φ : ℝ) (n : ℤ) : ℝ :=
  |(n : ℝ)| / C.properRadius φ

/-- The mass of the `n`th momentum mode is nonnegative. -/
lemma modeMass_nonneg (C : KaluzaKleinCircle) (φ : ℝ) (n : ℤ) :
    0 ≤ C.modeMass φ n := by
  unfold modeMass properRadius
  exact div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) C.radius_pos.le)

/-- The zero mode is massless. -/
lemma modeMass_zero (C : KaluzaKleinCircle) (φ : ℝ) : C.modeMass φ 0 = 0 := by
  simp [modeMass]

/-- A nonzero momentum mode has positive mass whenever the dilaton is nonzero. -/
lemma modeMass_pos (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    0 < C.modeMass φ n := by
  unfold modeMass
  apply div_pos
  · exact abs_pos.mpr (by exact_mod_cast hn)
  · exact C.properRadius_pos hφ

/-- A momentum mode vanishes only for zero quantum number when the dilaton is nonzero. -/
lemma modeMass_eq_zero_iff (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n : ℤ) :
    C.modeMass φ n = 0 ↔ n = 0 := by
  unfold modeMass
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact_mod_cast abs_eq_zero.mp h
    · exact absurd h (C.properRadius_pos hφ).ne'
  · intro h
    left
    simp [h]

/-- The mass spectrum is symmetric under `n ↦ -n`. -/
lemma modeMass_neg (C : KaluzaKleinCircle) (φ : ℝ) (n : ℤ) :
    C.modeMass φ (-n) = C.modeMass φ n := by
  simp [modeMass]

/-- The mass gap is the inverse proper radius `m_1 = 1 / (|φ| R)`. -/
lemma modeMass_one (C : KaluzaKleinCircle) (φ : ℝ) :
    C.modeMass φ 1 = 1 / C.properRadius φ := by
  simp [modeMass]

/-- Mass times proper radius equals the absolute momentum quantum number. -/
lemma modeMass_mul_properRadius (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n : ℤ) :
    C.modeMass φ n * C.properRadius φ = |(n : ℝ)| := by
  unfold modeMass
  exact div_mul_cancel₀ _ (C.properRadius_pos hφ).ne'

/-- The charge magnitude equals the mode mass times the dilaton magnitude. -/
lemma abs_charge_eq_modeMass_mul_abs_dilaton (C : KaluzaKleinCircle) {φ : ℝ}
    (hφ : φ ≠ 0) (n : ℤ) :
    |C.charge n| = C.modeMass φ n * |φ| := by
  rw [C.abs_charge n]
  unfold modeMass properRadius
  have hφα : |φ| ≠ 0 := abs_ne_zero.mpr hφ
  have hR : C.radius ≠ 0 := C.radius_pos.ne'
  field_simp [hφα, hR]

/-- For positive dilaton the magnitude of the charge-to-mass ratio of a nonzero mode is `φ`,
independent of the mode number and the compactification radius. -/
lemma abs_charge_div_modeMass (C : KaluzaKleinCircle) {φ : ℝ} (hφ : 0 < φ) {n : ℤ}
    (hn : n ≠ 0) : |C.charge n| / C.modeMass φ n = φ := by
  rw [C.abs_charge_eq_modeMass_mul_abs_dilaton hφ.ne' n, abs_of_pos hφ]
  have hm : C.modeMass φ n ≠ 0 := (C.modeMass_pos hφ.ne' hn).ne'
  field_simp [hm]

/-!

## C. Winding modes

A string-like mode wrapping the compact circle `w` times has mass proportional to the proper
circumference of the circle. In units where the Regge slope is `α' = 1` the winding mass is
`m_w = |w| |φ| R`, and the product of a momentum-mode mass and a winding-mode mass is independent
of the dilaton and the coordinate radius.

-/

/-- Winding-mode mass `m_w = |w| |φ| R` of a mode wrapping the compact circle `w` times, in units
where the Regge slope is `α' = 1` (unit winding tension `1 / (2π)`). -/
noncomputable def windingMass (C : KaluzaKleinCircle) (φ : ℝ) (w : ℤ) : ℝ :=
  |(w : ℝ)| * C.properRadius φ

/-- The winding-mode mass is nonnegative. -/
lemma windingMass_nonneg (C : KaluzaKleinCircle) (φ : ℝ) (w : ℤ) :
    0 ≤ C.windingMass φ w := by
  unfold windingMass properRadius
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) C.radius_pos.le)

/-- The zero winding mode is massless. -/
lemma windingMass_zero (C : KaluzaKleinCircle) (φ : ℝ) : C.windingMass φ 0 = 0 := by
  simp [windingMass]

/-- A nonzero winding mode has positive mass whenever the dilaton is nonzero. -/
lemma windingMass_pos (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) {w : ℤ} (hw : w ≠ 0) :
    0 < C.windingMass φ w := by
  unfold windingMass
  exact mul_pos (abs_pos.mpr (by exact_mod_cast hw)) (C.properRadius_pos hφ)

/-- A winding mode vanishes only for zero quantum number when the dilaton is nonzero. -/
lemma windingMass_eq_zero_iff (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (w : ℤ) :
    C.windingMass φ w = 0 ↔ w = 0 := by
  unfold windingMass
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact_mod_cast abs_eq_zero.mp h
    · exact absurd h (C.properRadius_pos hφ).ne'
  · intro h
    left
    simp [h]

/-- The winding mass spectrum is symmetric under `w ↦ -w`. -/
lemma windingMass_neg (C : KaluzaKleinCircle) (φ : ℝ) (w : ℤ) :
    C.windingMass φ (-w) = C.windingMass φ w := by
  simp [windingMass]

/-- The winding mass gap is the proper radius `m_1 = |φ| R`. -/
lemma windingMass_one (C : KaluzaKleinCircle) (φ : ℝ) :
    C.windingMass φ 1 = C.properRadius φ := by
  simp [windingMass]

/-- Winding mass divided by the proper radius equals the absolute winding number. -/
lemma windingMass_div_properRadius (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (w : ℤ) :
    C.windingMass φ w / C.properRadius φ = |(w : ℝ)| := by
  unfold windingMass
  exact mul_div_cancel_right₀ _ (C.properRadius_pos hφ).ne'

/-- The product of a momentum-mode mass and a winding-mode mass is `|n w|`, independent of the
compactification radius and the dilaton. -/
lemma modeMass_mul_windingMass (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n w : ℤ) :
    C.modeMass φ n * C.windingMass φ w = |(n : ℝ)| * |(w : ℝ)| := by
  unfold modeMass windingMass
  have hρ : C.properRadius φ ≠ 0 := (C.properRadius_pos hφ).ne'
  field_simp [hρ]

/-!

## D. Winding-charge quantization and combined mass spectrum

The winding charge `q_w = w φ² R = w |φ| ρ` is the momentum charge of the T-dual circle at
fixed dilaton and is quantized in integer multiples of the unit winding charge `φ² R`. A state
with momentum number `n` and winding number `w` has squared mass `m_{n,w}² = m_n² + m_w²`,
with combined mass `m_{n,w} = √(m_n² + m_w²)`.

-/

/-- Unit Kaluza–Klein winding charge `φ² R = |φ| ρ`, the spacing of the winding-charge lattice at
fixed dilaton. -/
noncomputable def unitWindingCharge (C : KaluzaKleinCircle) (φ : ℝ) : ℝ :=
  φ ^ 2 * C.radius

/-- The unit winding charge is positive whenever the dilaton does not vanish. -/
lemma unitWindingCharge_pos (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) :
    0 < C.unitWindingCharge φ := by
  unfold unitWindingCharge
  exact mul_pos (sq_pos_of_ne_zero hφ) C.radius_pos

/-- Kaluza–Klein winding charge `q_w = w φ² R` of a mode with winding number `w` and fixed
dilaton `φ`. -/
noncomputable def windingCharge (C : KaluzaKleinCircle) (φ : ℝ) (w : ℤ) : ℝ :=
  (w : ℝ) * (φ ^ 2 * C.radius)

/-- Every winding charge is an integer multiple of the unit winding charge. -/
lemma windingCharge_eq_int_mul_unitWindingCharge (C : KaluzaKleinCircle) (φ : ℝ) (w : ℤ) :
    C.windingCharge φ w = (w : ℝ) * C.unitWindingCharge φ := by
  rfl

/-- A winding charge vanishes only for zero winding number when the dilaton is nonzero. -/
lemma windingCharge_eq_zero_iff (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (w : ℤ) :
    C.windingCharge φ w = 0 ↔ w = 0 := by
  unfold windingCharge
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact_mod_cast h
    · exact absurd h (C.unitWindingCharge_pos hφ).ne'
  · intro h
    left
    simp [h]

/-- The winding-charge lattice is discrete: the winding-charge map is injective. -/
lemma windingCharge_injective (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) :
    Function.Injective (C.windingCharge φ) := by
  intro m n h
  unfold windingCharge at h
  have hU : φ ^ 2 * C.radius ≠ 0 := (C.unitWindingCharge_pos hφ).ne'
  exact_mod_cast mul_right_cancel₀ hU h

/-- Squared four-dimensional mass `m_{n,w}² = m_n² + m_w²` of a Kaluza–Klein state with momentum
number `n` and winding number `w` in units where the Regge slope is `α' = 1`. -/
noncomputable def combinedMassSquared (C : KaluzaKleinCircle) (φ : ℝ) (n w : ℤ) : ℝ :=
  C.modeMass φ n ^ 2 + C.windingMass φ w ^ 2

/-- The squared combined mass is nonnegative. -/
lemma combinedMassSquared_nonneg (C : KaluzaKleinCircle) (φ : ℝ) (n w : ℤ) :
    0 ≤ C.combinedMassSquared φ n w :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The combined mass vanishes exactly for zero momentum and winding numbers when the dilaton is
nonzero. -/
lemma combinedMassSquared_zero_iff (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n w : ℤ) :
    C.combinedMassSquared φ n w = 0 ↔ n = 0 ∧ w = 0 := by
  unfold combinedMassSquared
  constructor
  · intro h
    have hsq := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    have hmn : C.modeMass φ n = 0 := sq_eq_zero_iff.mp hsq.1
    have hwn : C.windingMass φ w = 0 := sq_eq_zero_iff.mp hsq.2
    exact ⟨(C.modeMass_eq_zero_iff hφ n).mp hmn, (C.windingMass_eq_zero_iff hφ w).mp hwn⟩
  · rintro ⟨rfl, rfl⟩
    simp [modeMass_zero, windingMass_zero]

/-- Combined four-dimensional mass `m_{n,w} = √(m_n² + m_w²)` of a state with momentum number `n`
and winding number `w`. -/
noncomputable def combinedMass (C : KaluzaKleinCircle) (φ : ℝ) (n w : ℤ) : ℝ :=
  Real.sqrt (C.combinedMassSquared φ n w)

/-- The combined mass is nonnegative. -/
lemma combinedMass_nonneg (C : KaluzaKleinCircle) (φ : ℝ) (n w : ℤ) :
    0 ≤ C.combinedMass φ n w :=
  Real.sqrt_nonneg _

/-- The square of the combined mass is the sum of the squared momentum and winding masses. -/
lemma combinedMass_sq (C : KaluzaKleinCircle) (φ : ℝ) (n w : ℤ) :
    C.combinedMass φ n w ^ 2 = C.combinedMassSquared φ n w :=
  Real.sq_sqrt (C.combinedMassSquared_nonneg φ n w)

/-- The combined mass vanishes exactly for zero momentum and winding numbers when the dilaton is
nonzero. -/
lemma combinedMass_zero_iff (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n w : ℤ) :
    C.combinedMass φ n w = 0 ↔ n = 0 ∧ w = 0 := by
  rw [combinedMass, Real.sqrt_eq_zero']
  constructor
  · intro hle
    exact (C.combinedMassSquared_zero_iff hφ n w).mp
      (le_antisymm hle (C.combinedMassSquared_nonneg φ n w))
  · intro h
    rw [(C.combinedMassSquared_zero_iff hφ n w).mpr h]

/-- The combined mass is positive whenever at least one of the momentum and winding numbers is
nonzero and the dilaton is nonzero. -/
lemma combinedMass_pos (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) {n w : ℤ}
    (h : n ≠ 0 ∨ w ≠ 0) : 0 < C.combinedMass φ n w := by
  rw [combinedMass, Real.sqrt_pos]
  have hne : C.combinedMassSquared φ n w ≠ 0 := by
    intro h0
    exact h.elim (fun hn => hn (C.combinedMassSquared_zero_iff hφ n w |>.mp h0).1)
      (fun hw => hw (C.combinedMassSquared_zero_iff hφ n w |>.mp h0).2)
  exact lt_of_le_of_ne (C.combinedMassSquared_nonneg φ n w) hne.symm

/-!

## E. T-duality

At fixed nonzero dilaton `φ` the T-dual circle has coordinate radius `1 / (φ² R)` and proper
radius `1 / ρ`, the reciprocal of the proper radius `ρ = |φ| R`. T-duality exchanges momentum and
winding modes: the momentum modes of the dual circle are the winding modes of the original
circle, and the winding charges are the momentum charges of the dual circle.

-/

/-- Coordinate radius `1 / (φ² R)` of the T-dual circle at fixed dilaton `φ`. -/
noncomputable def dualRadius (C : KaluzaKleinCircle) (φ : ℝ) : ℝ :=
  1 / (φ ^ 2 * C.radius)

/-- The dual coordinate radius is positive whenever the dilaton is nonzero. -/
lemma dualRadius_pos (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) :
    0 < C.dualRadius φ := by
  unfold dualRadius
  exact div_pos zero_lt_one (C.unitWindingCharge_pos hφ)

/-- The T-dual compactification circle at fixed dilaton `φ`. -/
noncomputable def dualCircle (C : KaluzaKleinCircle) (φ : ℝ) (hφ : φ ≠ 0) :
    KaluzaKleinCircle :=
  ⟨C.dualRadius φ, C.dualRadius_pos hφ⟩

/-- The radius of the dual circle is the dual radius. -/
@[simp] lemma dualCircle_radius (C : KaluzaKleinCircle) (φ : ℝ) (hφ : φ ≠ 0) :
    (C.dualCircle φ hφ).radius = C.dualRadius φ := rfl

/-- The proper radius of the T-dual circle is the reciprocal of the original proper radius. -/
lemma properRadius_dualCircle (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) :
    (C.dualCircle φ hφ).properRadius φ = 1 / C.properRadius φ := by
  rw [properRadius, dualCircle_radius]
  unfold dualRadius properRadius
  have hsq : φ ^ 2 = |φ| * |φ| := by
    rw [← sq_abs]
    ring
  rw [hsq]
  field_simp [abs_ne_zero.mpr hφ, C.radius_pos.ne']

/-- T-duality is involutive on the coordinate radius. -/
lemma dualCircle_dualCircle_radius (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) :
    ((C.dualCircle φ hφ).dualCircle φ hφ).radius = C.radius := by
  rw [dualCircle_radius (C.dualCircle φ hφ) φ hφ]
  unfold dualRadius
  rw [dualCircle_radius C φ hφ]
  unfold dualRadius
  have hφ2 : φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ
  have hR : C.radius ≠ 0 := C.radius_pos.ne'
  field_simp [hφ2, hR]

/-- Momentum modes of the T-dual circle are winding modes of the original circle. -/
lemma dualCircle_modeMass (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n : ℤ) :
    (C.dualCircle φ hφ).modeMass φ n = C.windingMass φ n := by
  unfold modeMass windingMass
  rw [C.properRadius_dualCircle hφ]
  have hρ : C.properRadius φ ≠ 0 := (C.properRadius_pos hφ).ne'
  field_simp [hρ]

/-- Winding modes of the T-dual circle are momentum modes of the original circle. -/
lemma dualCircle_windingMass (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (w : ℤ) :
    (C.dualCircle φ hφ).windingMass φ w = C.modeMass φ w := by
  unfold windingMass modeMass
  rw [C.properRadius_dualCircle hφ]
  have hρ : C.properRadius φ ≠ 0 := (C.properRadius_pos hφ).ne'
  field_simp [hρ]

/-- Momentum charges of the T-dual circle are winding charges of the original circle. -/
lemma dualCircle_charge (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n : ℤ) :
    (C.dualCircle φ hφ).charge n = C.windingCharge φ n := by
  unfold charge windingCharge
  rw [dualCircle_radius]
  unfold dualRadius
  have hφ2 : φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ
  have hR : C.radius ≠ 0 := C.radius_pos.ne'
  field_simp [hφ2, hR]

/-- T-duality exchanges the momentum and winding numbers in the combined mass spectrum. -/
lemma dualCircle_combinedMassSquared (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    (n w : ℤ) :
    (C.dualCircle φ hφ).combinedMassSquared φ n w = C.combinedMassSquared φ w n := by
  unfold combinedMassSquared
  rw [C.dualCircle_modeMass hφ n, C.dualCircle_windingMass hφ w]
  ring

/-- T-duality exchanges the momentum and winding numbers in the combined mass. -/
lemma dualCircle_combinedMass (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0) (n w : ℤ) :
    (C.dualCircle φ hφ).combinedMass φ n w = C.combinedMass φ w n := by
  unfold combinedMass
  rw [C.dualCircle_combinedMassSquared hφ n w]

/-!

## F. Mode generating and partition functions

The dimensionless mode generating function `G(q) = ∑_{n ∈ ℤ} q^{|n|}` converges for `|q| < 1`
and has the closed form `G(q) = (1 + q)/(1 - q)`. Substituting `q = exp(-β / ρ)` for momentum
modes and `q = exp(-β ρ)` for winding modes, where `ρ = |φ| R` is the proper radius, identifies
`G` with the thermal partition functions of the two towers. T-duality reciprocates `ρ`, so the
momentum and winding partition functions are exchanged.

-/

/-- Dimensionless mode-level generating function `G(q) = ∑' n : ℤ, q^{|n|}`. -/
noncomputable def modeGeneratingFunction (q : ℝ) : ℝ :=
  ∑' n : ℤ, q ^ n.natAbs

private lemma natAbs_neg_nat_add_one (n : ℕ) :
    (-((n : ℤ) + 1)).natAbs = n + 1 := by
  have h : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]


/-- The mode generating function is summable for `|q| < 1`. -/
lemma summable_modeGeneratingFunction {q : ℝ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa using summable_geometric_of_norm_lt_one hq
  · have hneg : (fun n : ℕ => q ^ (-(n + 1 : ℤ)).natAbs) = fun n : ℕ => q ^ (n + 1) := by
      funext n
      rw [natAbs_neg_nat_add_one n]
    rw [hneg]
    exact (summable_nat_add_iff (f := fun n : ℕ => q ^ n) 1).mpr
      (summable_geometric_of_norm_lt_one hq)

/-- Closed form `G(q) = (1 + q) / (1 - q)` of the mode generating function for `|q| < 1`. -/
lemma modeGeneratingFunction_eq {q : ℝ} (hq : ‖q‖ < 1) :
    modeGeneratingFunction q = (1 + q) / (1 - q) := by
  let f : ℤ → ℝ := fun n => q ^ n.natAbs
  change (∑' n : ℤ, f n) = (1 + q) / (1 - q)
  have hsumN : Summable (fun n : ℕ => f n) := by
    have hfun : (fun n : ℕ => f n) = fun n : ℕ => q ^ n := by
      funext n
      simp [f]
    rw [hfun]
    exact summable_geometric_of_norm_lt_one hq
  have hsumNeg : Summable (fun n : ℕ => f (-(n + 1))) := by
    have hfun : (fun n : ℕ => f (-(n + 1))) = fun n : ℕ => q ^ (n + 1) := by
      funext n
      simp only [f]
      rw [natAbs_neg_nat_add_one n]
    rw [hfun]
    exact (summable_nat_add_iff (f := fun n : ℕ => q ^ n) 1).mpr
      (summable_geometric_of_norm_lt_one hq)
  rw [tsum_of_nat_of_neg_add_one (f := f) hsumN hsumNeg]
  have hN : (∑' n : ℕ, f n) = (1 - q)⁻¹ := by
    have hfun : (fun n : ℕ => f n) = fun n : ℕ => q ^ n := by
      funext n
      simp [f]
    rw [hfun]
    exact tsum_geometric_of_norm_lt_one hq
  have hNq : (∑' n : ℕ, q ^ n) = (1 - q)⁻¹ := tsum_geometric_of_norm_lt_one hq
  have hneg : (∑' n : ℕ, f (-(n + 1))) = q * (1 - q)⁻¹ := by
    have hfun : (fun n : ℕ => f (-(n + 1))) = fun n : ℕ => q * q ^ n := by
      funext n
      simp only [f]
      rw [natAbs_neg_nat_add_one n, pow_succ']
    rw [hfun, tsum_mul_left, hNq]
  rw [hN, hneg, div_eq_mul_inv]
  ring

/-- Thermal partition function `Z_m(β) = ∑' n : ℤ, exp(-β m_n)` of the momentum-mode tower. -/
noncomputable def momentumPartitionFunction (C : KaluzaKleinCircle) (φ β : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-β * C.modeMass φ n)

/-- Thermal partition function `Z_w(β) = ∑' w : ℤ, exp(-β m_w)` of the winding-mode tower. -/
noncomputable def windingPartitionFunction (C : KaluzaKleinCircle) (φ β : ℝ) : ℝ :=
  ∑' w : ℤ, Real.exp (-β * C.windingMass φ w)

/-- Generating function `G(exp(-β / ρ))` associated with the momentum tower at proper radius
`ρ = |φ| R`. -/
noncomputable def momentumGeneratingFunction (C : KaluzaKleinCircle) (φ β : ℝ) : ℝ :=
  modeGeneratingFunction (Real.exp (-(β / C.properRadius φ)))

/-- Generating function `G(exp(-β ρ))` associated with the winding tower at proper radius
`ρ = |φ| R`. -/
noncomputable def windingGeneratingFunction (C : KaluzaKleinCircle) (φ β : ℝ) : ℝ :=
  modeGeneratingFunction (Real.exp (-(β * C.properRadius φ)))

private lemma exp_neg_mul_modeMass_eq (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    (β : ℝ) (n : ℤ) :
    Real.exp (-β * C.modeMass φ n) =
      Real.exp (-(β / C.properRadius φ)) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  congr 1
  unfold modeMass
  have hρ : C.properRadius φ ≠ 0 := (C.properRadius_pos hφ).ne'
  have hcast : |(n : ℝ)| = (n.natAbs : ℝ) := by simp
  rw [hcast]
  field_simp [hρ]

private lemma exp_neg_mul_windingMass_eq (C : KaluzaKleinCircle) {φ : ℝ} (β : ℝ) (w : ℤ) :
    Real.exp (-β * C.windingMass φ w) =
      Real.exp (-(β * C.properRadius φ)) ^ w.natAbs := by
  rw [← Real.exp_nat_mul]
  congr 1
  unfold windingMass
  have hcast : |(w : ℝ)| = (w.natAbs : ℝ) := by simp
  rw [hcast]
  ring

/-- The momentum-tower partition function is summable for positive inverse temperature. -/
lemma summable_momentumPartitionFunction (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℤ => Real.exp (-β * C.modeMass φ n)) := by
  have hρ : 0 < C.properRadius φ := C.properRadius_pos hφ
  have hq : ‖Real.exp (-(β / C.properRadius φ))‖ < 1 := by
    have hqpos : 0 < Real.exp (-(β / C.properRadius φ)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hqpos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (div_pos hβ hρ)
  exact (summable_modeGeneratingFunction hq).congr fun n =>
    (C.exp_neg_mul_modeMass_eq hφ β n).symm

/-- The winding-tower partition function is summable for positive inverse temperature. -/
lemma summable_windingPartitionFunction (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    Summable (fun w : ℤ => Real.exp (-β * C.windingMass φ w)) := by
  have hρ : 0 < C.properRadius φ := C.properRadius_pos hφ
  have hq : ‖Real.exp (-(β * C.properRadius φ))‖ < 1 := by
    have hqpos : 0 < Real.exp (-(β * C.properRadius φ)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hqpos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos hβ hρ)
  exact (summable_modeGeneratingFunction hq).congr fun w =>
    (C.exp_neg_mul_windingMass_eq β w).symm

/-- The momentum-tower partition function is the mode generating function at
`q = exp(-β / ρ)`. -/
lemma momentumPartitionFunction_eq_generatingFunction (C : KaluzaKleinCircle) {φ : ℝ}
    (hφ : φ ≠ 0) (β : ℝ) :
    C.momentumPartitionFunction φ β = C.momentumGeneratingFunction φ β := by
  unfold momentumPartitionFunction momentumGeneratingFunction modeGeneratingFunction
  exact tsum_congr fun n => C.exp_neg_mul_modeMass_eq hφ β n

/-- The winding-tower partition function is the mode generating function at `q = exp(-β ρ)`. -/
lemma windingPartitionFunction_eq_generatingFunction (C : KaluzaKleinCircle) (φ β : ℝ) :
    C.windingPartitionFunction φ β = C.windingGeneratingFunction φ β := by
  unfold windingPartitionFunction windingGeneratingFunction modeGeneratingFunction
  exact tsum_congr fun w => C.exp_neg_mul_windingMass_eq β w

/-- Closed form of the momentum-tower partition function in terms of
`q = exp(-β / ρ)`. -/
lemma momentumPartitionFunction_eq (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    C.momentumPartitionFunction φ β =
      (1 + Real.exp (-(β / C.properRadius φ))) /
        (1 - Real.exp (-(β / C.properRadius φ))) := by
  rw [C.momentumPartitionFunction_eq_generatingFunction hφ β]
  have hρ : 0 < C.properRadius φ := C.properRadius_pos hφ
  have hq : ‖Real.exp (-(β / C.properRadius φ))‖ < 1 := by
    have hqpos : 0 < Real.exp (-(β / C.properRadius φ)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hqpos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (div_pos hβ hρ)
  exact modeGeneratingFunction_eq hq

/-- Closed form of the winding-tower partition function in terms of `q = exp(-β ρ)`. -/
lemma windingPartitionFunction_eq (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    C.windingPartitionFunction φ β =
      (1 + Real.exp (-(β * C.properRadius φ))) /
        (1 - Real.exp (-(β * C.properRadius φ))) := by
  rw [C.windingPartitionFunction_eq_generatingFunction φ β]
  have hρ : 0 < C.properRadius φ := C.properRadius_pos hφ
  have hq : ‖Real.exp (-(β * C.properRadius φ))‖ < 1 := by
    have hqpos : 0 < Real.exp (-(β * C.properRadius φ)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hqpos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos hβ hρ)
  exact modeGeneratingFunction_eq hq

/-- T-duality exchanges the momentum and winding thermal partition functions. -/
lemma dualCircle_momentumPartitionFunction (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    (β : ℝ) :
    (C.dualCircle φ hφ).momentumPartitionFunction φ β = C.windingPartitionFunction φ β := by
  unfold momentumPartitionFunction windingPartitionFunction
  exact tsum_congr fun n => by rw [C.dualCircle_modeMass hφ n]

/-- T-duality exchanges the winding and momentum thermal partition functions. -/
lemma dualCircle_windingPartitionFunction (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    (β : ℝ) :
    (C.dualCircle φ hφ).windingPartitionFunction φ β = C.momentumPartitionFunction φ β := by
  unfold windingPartitionFunction momentumPartitionFunction
  exact tsum_congr fun w => by rw [C.dualCircle_windingMass hφ w]

/-- T-duality exchanges the momentum and winding generating functions. -/
lemma dualCircle_momentumGeneratingFunction (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    (β : ℝ) :
    (C.dualCircle φ hφ).momentumGeneratingFunction φ β = C.windingGeneratingFunction φ β := by
  unfold momentumGeneratingFunction windingGeneratingFunction
  rw [C.properRadius_dualCircle hφ]
  have hρ : C.properRadius φ ≠ 0 := (C.properRadius_pos hφ).ne'
  have harg : -(β / (1 / C.properRadius φ)) = -(β * C.properRadius φ) := by
    field_simp [hρ]
  rw [harg]

/-- T-duality exchanges the winding and momentum generating functions. -/
lemma dualCircle_windingGeneratingFunction (C : KaluzaKleinCircle) {φ : ℝ} (hφ : φ ≠ 0)
    (β : ℝ) :
    (C.dualCircle φ hφ).windingGeneratingFunction φ β = C.momentumGeneratingFunction φ β := by
  unfold windingGeneratingFunction momentumGeneratingFunction
  rw [C.properRadius_dualCircle hφ]
  have hρ : C.properRadius φ ≠ 0 := (C.properRadius_pos hφ).ne'
  have harg : -(β * (1 / C.properRadius φ)) = -(β / C.properRadius φ) := by
    field_simp [hρ]
  rw [harg]

end KaluzaKleinCircle

end KaluzaKlein

end Modified

end GeneralRelativity
