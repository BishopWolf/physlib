/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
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
momentum-mode mass and a winding-mode mass is independent of `φ` and `R`.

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

## iii. Table of contents

- A. Compact circle geometry
- B. Momentum modes and charge quantization
- C. Winding modes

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

end KaluzaKleinCircle

end KaluzaKlein

end Modified

end GeneralRelativity
