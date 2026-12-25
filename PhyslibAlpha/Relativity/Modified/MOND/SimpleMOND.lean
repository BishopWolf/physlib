/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.MOND.Basic
public import PhyslibAlpha.Relativity.Modified.MOND.InterpolatingFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The explicit simple-MOND acceleration

The nonnegative acceleration solving the MOND relation for the simple interpolating function.

## i. Overview

For the simple interpolating function `simpleMu`, the MOND relation `μ(a / a₀) a = g_N` reduces
to the quadratic `a² = g_N (a₀ + a)`, whose nonnegative root gives an explicit acceleration.

## ii. Key results

- `MONDTheory.simpleMONDAcceleration` : the explicit nonnegative acceleration.
- `MONDTheory.simpleMONDAcceleration_nonneg`,
  `MONDTheory.simpleMONDAcceleration_relation` : its sign and the MOND relation it solves.

## iii. Table of contents

- A. Simple-MOND acceleration solution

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

## A. Simple-MOND acceleration solution

For the simple interpolating function `simpleMu`, the MOND relation `μ(a / a₀) a = g_N` reduces
to the quadratic `a² = g_N (a₀ + a)`, whose nonnegative root gives an explicit acceleration.

-/

/-- Explicit simple-MOND acceleration solving `simpleMu (a / a₀) a = g_N`: the nonnegative root
`(g_N + √(g_N² + 4 a₀ g_N)) / 2` of `a² - g_N a - a₀ g_N = 0`. -/
noncomputable def MONDTheory.simpleMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  (gN + Real.sqrt (gN ^ 2 + 4 * T.a0.val * gN)) / 2

/-- Evaluation of the simple-MOND acceleration. -/
lemma MONDTheory.simpleMONDAcceleration_eq (T : MONDTheory) (gN : ℝ) :
    T.simpleMONDAcceleration gN = (gN + Real.sqrt (gN ^ 2 + 4 * T.a0.val * gN)) / 2 := rfl

/-- For nonnegative `a₀` and `g_N`, the simple-MOND acceleration is nonnegative. -/
lemma MONDTheory.simpleMONDAcceleration_nonneg (T : MONDTheory) (ha0 : 0 ≤ T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) : 0 ≤ T.simpleMONDAcceleration gN := by
  have hsq : 0 ≤ gN ^ 2 + 4 * T.a0.val * gN := by positivity
  have hroot : 0 ≤ Real.sqrt (gN ^ 2 + 4 * T.a0.val * gN) := Real.sqrt_nonneg _
  rw [MONDTheory.simpleMONDAcceleration_eq]
  linarith

/-- The simple-MOND acceleration satisfies the quadratic `a² = g_N a + a₀ g_N`. -/
lemma MONDTheory.simpleMONDAcceleration_sq (T : MONDTheory) (ha0 : 0 ≤ T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.simpleMONDAcceleration gN ^ 2 =
      gN * T.simpleMONDAcceleration gN + T.a0.val * gN := by
  have hsq : 0 ≤ gN ^ 2 + 4 * T.a0.val * gN := by positivity
  have hroot := Real.sq_sqrt hsq
  rw [MONDTheory.simpleMONDAcceleration_eq]
  nlinarith [hroot]

/-- The simple-MOND acceleration satisfies the MOND relation with the simple interpolating
function for positive `a₀` and nonnegative Newtonian acceleration. -/
lemma MONDTheory.simpleMONDAcceleration_relation (T : MONDTheory) (ha0 : 0 < T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.Relation simpleMu (T.simpleMONDAcceleration gN) gN := by
  have hsq := T.simpleMONDAcceleration_sq ha0.le hgN
  have hnonneg := T.simpleMONDAcceleration_nonneg ha0.le hgN
  have ha0ne : T.a0.val ≠ 0 := ha0.ne'
  have hden : T.a0.val + T.simpleMONDAcceleration gN ≠ 0 := by linarith
  have hmu : simpleMu (T.simpleMONDAcceleration gN / T.a0.val) =
      T.simpleMONDAcceleration gN / (T.a0.val + T.simpleMONDAcceleration gN) := by
    simp only [simpleMu]
    field_simp [ha0ne, hden]
  rw [MONDTheory.Relation, hmu]
  field_simp [hden]
  nlinarith [hsq]

end MOND

end GeneralRelativity.Modified
