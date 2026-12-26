/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import PhyslibAlpha.Relativity.Modified.AqualVariation.Basic

/-!

# An explicit free function for the standard-MOND AQUAL action

The explicit AQUAL free function `F(y) = √(y(1 + y)) - arsinh(√y)` and its first two
derivatives, realizing `AqualFreeFunction` for the shared standard interpolating function.

## i. Overview

The AQUAL action is written in terms of a free function `F` of `y = |∇φ|² / a0²`, with the MOND
interpolating function recovered from `F'(y) = μ(√y)`. For the standard interpolating function
`μ(x) = x / √(1 + x²)`, the free function is
`F(y) = √(y(1 + y)) - arsinh(√y)`. Its first derivative is `√y / √(1 + y)` and its second
derivative is `1 / (2 √y (1 + y)^{3/2})`, both on positive arguments. These identities realize the
`AqualFreeFunction` structure for the standard interpolant.

## ii. Key results

- `standardAqualFreeFunction` : the explicit free function
  `F(y) = √(y(1 + y)) - arsinh(√y)`.
- `standardAqualFreeFunctionDeriv`, `standardAqualFreeFunctionSecondDeriv` : its first and second
  derivatives `F'(y) = √y / √(1 + y)` and `F''(y) = 1 / (2 √y (1 + y)^{3/2})`.
- `hasDerivAt_standardAqualFreeFunction`, `hasDerivAt_standardAqualFreeFunctionDeriv` : the
  derivative proofs for `F` and `F'` on positive arguments.
- `standardAqualFreeFunctionStructure` : the standard interpolant packaged as an
  `AqualFreeFunction`.
- `standardAqualFreeFunctionDeriv_fieldArg` : the field-argument identity
  `F'(φ'² / a₀²) = standardMu (|φ'| / a₀)`.
- `standardAqualFreeFunction_stationary_iff` : stationarity of the one-dimensional AQUAL action
  with this explicit free function is the AQUAL field equation.

## iii. Table of contents

- A. The free function and its derivatives
- B. Realizing the AQUAL free-function structure
- C. The explicit standard field equation

## iv. References

* Jacob Bekenstein and Mordehai Milgrom, *Does the Missing Mass Problem Signal the Breakdown of
  Newtonian Gravity?*, *The Astrophysical Journal* 286, pp. 7-14 (1984), Sec. II
  (https://doi.org/10.1086/162570). [ref: BekensteinMilgrom1984]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]

-/

@[expose] public section

namespace GeneralRelativity.Modified

open Dimension
open GeneralRelativity.Modified.Common

/-! ## A. The free function and its derivatives -/

/-- The AQUAL free function whose derivative is the standard interpolating function:
`F(y) = √(y(1 + y)) - arsinh(√y)`. -/
noncomputable def standardAqualFreeFunction (y : ℝ) : ℝ :=
  Real.sqrt (y * (1 + y)) - Real.arsinh (Real.sqrt y)

/-- The first derivative `F'(y) = √y / √(1 + y)` of `standardAqualFreeFunction`. -/
noncomputable def standardAqualFreeFunctionDeriv (y : ℝ) : ℝ :=
  Real.sqrt y / Real.sqrt (1 + y)

/-- The second derivative `F''(y) = 1 / (2 √y (1 + y)^{3/2})` of
`standardAqualFreeFunction`. -/
noncomputable def standardAqualFreeFunctionSecondDeriv (y : ℝ) : ℝ :=
  1 / (2 * Real.sqrt y * Real.sqrt (1 + y) ^ 3)

/-- On positive arguments the first derivative is `standardMu (√y)`. -/
lemma standardAqualFreeFunctionDeriv_eq_standardMu {y : ℝ} (hy : 0 < y) :
    standardAqualFreeFunctionDeriv y = standardMu (Real.sqrt y) := by
  unfold standardAqualFreeFunctionDeriv standardMu
  rw [Real.sq_sqrt hy.le]

/-- Derivative of `√(1 + y)` away from `y = -1`. -/
private lemma hasDerivAt_sqrt_one_add (y : ℝ) (hy : 1 + y ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 + s)) (1 / (2 * Real.sqrt (1 + y))) y := by
  have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 y := by
    simpa using (hasDerivAt_id y).const_add (1 : ℝ)
  simpa using hlin.sqrt hy

/-- The derivative of the first derivative `F'(y) = √y / √(1 + y)` is
`1 / (2 √y (1 + y)^{3/2})` on positive arguments. -/
lemma hasDerivAt_standardAqualFreeFunctionDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt standardAqualFreeFunctionDeriv
      (standardAqualFreeFunctionSecondDeriv y) y := by
  have h1y : 0 < 1 + y := by linarith
  have hyne : y ≠ 0 := hy.ne'
  have h1yne : 1 + y ≠ 0 := h1y.ne'
  have hnum : HasDerivAt (fun s : ℝ => Real.sqrt s) (1 / (2 * Real.sqrt y)) y :=
    Real.hasDerivAt_sqrt hyne
  have hden : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s))
      (1 / (2 * Real.sqrt (1 + y))) y :=
    hasDerivAt_sqrt_one_add y h1yne
  have hdenval : Real.sqrt (1 + y) ≠ 0 := (Real.sqrt_pos.mpr h1y).ne'
  have hyroot : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hquot := hnum.div hden hdenval
  unfold standardAqualFreeFunctionDeriv standardAqualFreeFunctionSecondDeriv
  convert hquot using 1
  field_simp [hyroot, hdenval]
  simp only [Real.sq_sqrt hy.le, Real.sq_sqrt h1y.le]
  ring

/-- The derivative of `F(y) = √(y(1 + y)) - arsinh(√y)` is the standard interpolating function:
`F'(y) = standardMu (√y)` on positive arguments. -/
lemma hasDerivAt_standardAqualFreeFunction {y : ℝ} (hy : 0 < y) :
    HasDerivAt standardAqualFreeFunction (standardMu (Real.sqrt y)) y := by
  have h1y : 0 < 1 + y := by linarith
  have hprodpos : 0 < y * (1 + y) := mul_pos hy h1y
  have hprod : HasDerivAt (fun s : ℝ => s * (1 + s)) (1 + 2 * y) y := by
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 y := by
      simpa using (hasDerivAt_id y).const_add (1 : ℝ)
    have h := (hasDerivAt_id y).mul hlin
    convert h using 1
    · funext s
      rfl
    · simp only [id_eq]
      ring
  have hsqrtprod : HasDerivAt (fun s : ℝ => Real.sqrt (s * (1 + s)))
      ((1 + 2 * y) / (2 * Real.sqrt (y * (1 + y)))) y :=
    hprod.sqrt hprodpos.ne'
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt s) (1 / (2 * Real.sqrt y)) y :=
    Real.hasDerivAt_sqrt hy.ne'
  have harsinh_raw := hsqrt.arsinh
  have hprodroot : Real.sqrt (y * (1 + y)) ≠ 0 := (Real.sqrt_pos.mpr hprodpos).ne'
  have hyroot : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have h1yroot : Real.sqrt (1 + y) ≠ 0 := (Real.sqrt_pos.mpr h1y).ne'
  have harsinh : HasDerivAt (fun s : ℝ => Real.arsinh (Real.sqrt s))
      (1 / (2 * Real.sqrt (y * (1 + y)))) y := by
    convert harsinh_raw using 1
    simp only [smul_eq_mul]
    rw [Real.sq_sqrt hy.le]
    have hrootprod : Real.sqrt (1 + y) * Real.sqrt y = Real.sqrt (y * (1 + y)) := by
      rw [Real.sqrt_mul hy.le (1 + y)]
      ring
    rw [← hrootprod]
    field_simp [hprodroot, hyroot, h1yroot]
  have hsub := hsqrtprod.sub harsinh
  unfold standardAqualFreeFunction
  convert hsub using 1
  rw [← standardAqualFreeFunctionDeriv_eq_standardMu hy]
  unfold standardAqualFreeFunctionDeriv
  rw [Real.sqrt_mul hy.le (1 + y)]
  field_simp [hyroot, h1yroot]
  rw [Real.sq_sqrt hy.le]
  ring

/-! ## B. Realizing the AQUAL free-function structure -/

/-- The standard interpolating function packaged as an `AqualFreeFunction` with its explicit
free function and first two derivatives. -/
noncomputable def standardAqualFreeFunctionStructure : AqualFreeFunction where
  F := standardAqualFreeFunction
  F' := standardAqualFreeFunctionDeriv
  F'' := standardAqualFreeFunctionSecondDeriv
  hasDeriv := fun y hy => by
    rw [standardAqualFreeFunctionDeriv_eq_standardMu hy]
    exact hasDerivAt_standardAqualFreeFunction hy
  hasDeriv' := fun y hy => hasDerivAt_standardAqualFreeFunctionDeriv hy
  interpolating := fun y hy => standardAqualFreeFunctionDeriv_eq_standardMu hy

/-! ## C. The explicit standard field equation -/

/-- The field-argument identity `F'(φ'² / a₀²) = standardMu (|φ'| / a₀)` for positive `a₀`. -/
lemma standardAqualFreeFunctionDeriv_fieldArg (a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) (phi' : ℝ) (ha0 :
    0 < a0.val) :
    standardAqualFreeFunctionDeriv (phi' ^ 2 / a0.val ^ 2) =
      standardMu (|phi'| / a0.val) := by
  have hsqrtdiv : Real.sqrt (phi' ^ 2 / a0.val ^ 2) = |phi'| / a0.val := by
    rw [Real.sqrt_div (sq_nonneg phi'), Real.sqrt_sq_eq_abs, Real.sqrt_sq ha0.le]
  have hsq : phi' ^ 2 / a0.val ^ 2 = (|phi'| / a0.val) ^ 2 := by
    rw [div_pow, sq_abs]
  unfold standardAqualFreeFunctionDeriv standardMu
  rw [hsqrtdiv, hsq]

/-- Stationarity of the one-dimensional AQUAL action with the explicit standard free function is
the AQUAL field equation. -/
lemma standardAqualFreeFunction_stationary_iff (a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ) (G :
    GravitationalConstant) (rho phi' phi'' : ℝ) (hG : (G : ℝ) ≠ 0) :
    aqualEulerLagrangeResidual a0 G rho phi' phi''
        standardAqualFreeFunctionStructure.F' standardAqualFreeFunctionStructure.F'' = 0 ↔
      IsAqualSolution G rho
        (aqualDivergence1D a0 phi' phi''
          standardAqualFreeFunctionStructure.F' standardAqualFreeFunctionStructure.F'') :=
  aqualFreeFunction_stationary_iff standardAqualFreeFunctionStructure a0 G rho phi' phi'' hG

end GeneralRelativity.Modified
