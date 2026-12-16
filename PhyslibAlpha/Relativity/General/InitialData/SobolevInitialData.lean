/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.InitialData.WaveEnergy3D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Sobolev H¹ norms, embedding and trace estimates

## i. Overview

The Cauchy problem for the Einstein equations is posed in Sobolev spaces: the
hyperbolic reduction is solved in `H^s`, and the energy estimates behind it need
a norm that controls a field together with its first spatial derivatives on a
bounded box.  This file supplies the 1D and 3D-box Sobolev `H¹` energy norms,
their nonnegativity and component dominance inequalities, the 1D Sobolev
embedding `H¹([0, L]) ↪ L^∞([0, L])`, and the 1D boundary trace estimate.

## ii. Key results

- `sobolevH1NormSq1D` : the squared `H¹` energy `∫₀^L (u² + u'²)` of a field on
  an interval, with nonnegativity and the two dominance inequalities
  `l2_le_sobolevH1_1D` and `deriv_l2_le_sobolevH1_1D`.
- `sobolev_embedding_1D` : the `H¹([0, L]) → L^∞([0, L])` bound, proved from the
  Fundamental Theorem of Calculus and Cauchy–Schwarz.
- `trace_estimate_1D` : the boundary trace of a field is controlled by its `H¹`
  energy.
- `sobolevH1NormSq3D` : the same energy on a closed 3D box, which bounds the `L²`
  and gradient integrals separately (`l2_le_sobolevH1_3D`,
  `grad_le_sobolevH1_3D`).

## iii. Table of contents

- A. 1D Sobolev H¹ norm, Sobolev embedding, and trace estimate
- B. 3D-box Sobolev H¹ norm

## iv. References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §5.6.
  [ref: Evans2010PDE]

-/
@[expose] public section

open GeneralRelativity.InitialData
open MeasureTheory Filter Topology
open scoped Interval

namespace GeneralRelativity.InitialData

/-! ## A. 1D Sobolev H¹ norm, Sobolev embedding, and trace estimate -/

/-- Squared `H¹([a, b])` Sobolev norm `∫ u² + ∫ (u')²`. -/
noncomputable def sobolevH1NormSq1D (u u' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in a..b, u x ^ 2) + (∫ x in a..b, u' x ^ 2)

lemma sobolevH1NormSq1D_nonneg (u u' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ sobolevH1NormSq1D u u' a b := by
  rw [sobolevH1NormSq1D]
  exact add_nonneg
    (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)

lemma l2_le_sobolevH1_1D (u u' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, u x ^ 2) ≤ sobolevH1NormSq1D u u' a b := by
  rw [sobolevH1NormSq1D]
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun x => u' x ^ 2)
    fun _ _ => sq_nonneg _
  linarith

lemma deriv_l2_le_sobolevH1_1D (u u' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, u' x ^ 2) ≤ sobolevH1NormSq1D u u' a b := by
  rw [sobolevH1NormSq1D]
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun x => u x ^ 2)
    fun _ _ => sq_nonneg _
  linarith

/-- Normalisation of the quadratic form `C t² - 2 B t + x` at its minimiser `t = B / C`:
multiplying by `C ≠ 0` clears the denominator and yields `C x - B²`. -/
private lemma quadratic_form_mul {B C x : ℝ} (hC : C ≠ 0) :
    C * (C * (B / C) ^ 2 - 2 * B * (B / C) + x) = C * x - B ^ 2 := by
  field_simp [hC]
  ring

/-- Cauchy–Schwarz inequality on `[0, x]`: `(∫₀ˣ f)² ≤ x ∫₀ˣ f²`. -/
lemma sq_intervalIntegral_le (f : ℝ → ℝ) (hf : Continuous f) {x : ℝ} (hx : 0 ≤ x) :
    (∫ s in (0 : ℝ)..x, f s) ^ 2 ≤ x * ∫ s in (0 : ℝ)..x, f s ^ 2 := by
  let B : ℝ := ∫ s in (0 : ℝ)..x, f s
  let C : ℝ := ∫ s in (0 : ℝ)..x, f s ^ 2
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hx fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ C * t ^ 2 - 2 * B * t + x := by
    intro t
    have hi : 0 ≤ ∫ s in (0 : ℝ)..x, (t * f s - 1) ^ 2 :=
      intervalIntegral.integral_nonneg hx fun _ _ => sq_nonneg _
    have hexp : (fun s : ℝ => (t * f s - 1) ^ 2) =
        fun s : ℝ => t ^ 2 * f s ^ 2 + (-(2 * t) * f s + 1) := by
      funext s
      ring
    have int1 : IntervalIntegrable (fun s : ℝ => t ^ 2 * f s ^ 2) volume 0 x :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable 0 x
    have int2 : IntervalIntegrable (fun s : ℝ => -(2 * t) * f s) volume 0 x :=
      (continuous_const.mul hf).intervalIntegrable 0 x
    have int3 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x :=
      continuous_const.intervalIntegrable 0 x
    rw [hexp, intervalIntegral.integral_add int1 (int2.add int3),
      intervalIntegral.integral_add int2 int3,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul, sub_zero] at hi
    change 0 ≤ t ^ 2 * C + (-(2 * t) * B + x * 1) at hi
    linarith
  by_cases hC0 : C = 0
  · by_cases hB0 : B = 0
    · simp [B, hB0, C, hC0]
    · have hbad := hquad ((x + 1) / (2 * B))
      dsimp only [C, B] at hbad ⊢
      simp only [C] at hC0
      rw [hC0, zero_mul, zero_sub] at hbad
      have hsimp : 2 * (∫ s in (0 : ℝ)..x, f s) * ((x + 1) / (2 * (∫ s in (0 : ℝ)..x, f s))) =
          x + 1 := by
        change (∫ s in (0 : ℝ)..x, f s) ≠ 0 at hB0
        field_simp [hB0]
      linarith
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hmin := hquad (B / C)
    have hmul : 0 ≤ C * (C * (B / C) ^ 2 - 2 * B * (B / C) + x) :=
      mul_nonneg hC hmin
    have halg : C * (C * (B / C) ^ 2 - 2 * B * (B / C) + x) = C * x - B ^ 2 :=
      quadratic_form_mul hC0
    rw [halg] at hmul
    change B ^ 2 ≤ x * C
    linarith

/-- **1D Sobolev embedding `H¹([0, L]) ↪ L^∞([0, L])`**:
if `u 0 = 0`, then `u(x)² ≤ L ∫₀ᴸ (u')²` for every `x ∈ [0, L]`. -/
lemma sobolev_embedding_1D (u u' : ℝ → ℝ)
    (hderiv : ∀ s, HasDerivAt u (u' s) s) (hu' : Continuous u')
    (hu0 : u 0 = 0) {x L : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    u x ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
  have hint_x : IntervalIntegrable u' volume 0 x := hu'.intervalIntegrable 0 x
  have hftc : (∫ s in (0 : ℝ)..x, u' s) = u x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) hint_x
    linarith
  have hcs := sq_intervalIntegral_le u' hu' hx0
  rw [hftc] at hcs
  have hint2_x : IntervalIntegrable (fun s => u' s ^ 2) volume 0 x :=
    (hu'.pow 2).intervalIntegrable 0 x
  have hint2_L : IntervalIntegrable (fun s => u' s ^ 2) volume x L :=
    (hu'.pow 2).intervalIntegrable x L
  have htail : 0 ≤ ∫ s in x..L, u' s ^ 2 :=
    intervalIntegral.integral_nonneg hxL fun _ _ => sq_nonneg _
  have hsplit : (∫ s in (0 : ℝ)..x, u' s ^ 2) + (∫ s in x..L, u' s ^ 2) =
      ∫ s in (0 : ℝ)..L, u' s ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals hint2_x hint2_L
  have hmono_int : (∫ s in (0 : ℝ)..x, u' s ^ 2) ≤ ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
    linarith
  have hmono_x : x * (∫ s in (0 : ℝ)..x, u' s ^ 2) ≤
      L * (∫ s in (0 : ℝ)..L, u' s ^ 2) :=
    mul_le_mul hxL hmono_int
      (intervalIntegral.integral_nonneg hx0 fun _ _ => sq_nonneg _)
      (le_trans hx0 hxL)
  exact le_trans hcs hmono_x

/-- **1D Sobolev trace estimate**: the boundary value `u(0)²` is controlled by
the `H¹([0, L])` norm:
`u(0)² ≤ (2 / L) ∫₀ᴸ u² + 2 L ∫₀ᴸ (u')²`. -/
lemma trace_estimate_1D (u u' : ℝ → ℝ)
    (hderiv : ∀ s, HasDerivAt u (u' s) s) (hu' : Continuous u')
    {L : ℝ} (hL : 0 < L) :
    u 0 ^ 2 ≤ (2 / L) * (∫ s in (0 : ℝ)..L, u s ^ 2) +
      2 * L * (∫ s in (0 : ℝ)..L, u' s ^ 2) := by
  have huC : Continuous u := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  have hint2_u : IntervalIntegrable (fun s => u s ^ 2) volume 0 L :=
    (huC.pow 2).intervalIntegrable 0 L
  have hint2_u' : IntervalIntegrable (fun s => u' s ^ 2) volume 0 L :=
    (hu'.pow 2).intervalIntegrable 0 L
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) L,
      u 0 ^ 2 ≤ 2 * u y ^ 2 + 2 * L * ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
    intro y hy
    have hftc : (∫ s in (0 : ℝ)..y, u' s) = u y - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hu'.intervalIntegrable 0 y)
    have hcs := sq_intervalIntegral_le u' hu' hy.1
    have hmono : (∫ s in (0 : ℝ)..y, u' s ^ 2) ≤ ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
      have h1 : IntervalIntegrable (fun s : ℝ => u' s ^ 2) volume (0 : ℝ) y :=
        (hu'.pow 2).intervalIntegrable 0 y
      have h2 : IntervalIntegrable (fun s : ℝ => u' s ^ 2) volume y L :=
        (hu'.pow 2).intervalIntegrable y L
      have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have h4 : 0 ≤ ∫ s in y..L, u' s ^ 2 :=
        intervalIntegral.integral_nonneg hy.2 fun _ _ => sq_nonneg _
      linarith
    have hyC : 0 ≤ ∫ s in (0 : ℝ)..y, u' s ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 fun _ _ => sq_nonneg _
    have hsq : (u y - u 0) ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, u' s ^ 2 := by
      rw [← hftc]
      exact le_trans hcs (mul_le_mul hy.2 hmono hyC hL.le)
    have htwo : u 0 ^ 2 ≤ 2 * u y ^ 2 + 2 * (u y - u 0) ^ 2 := by
      nlinarith [sq_nonneg (u 0 - 2 * u y)]
    linarith
  have hconst_int : IntervalIntegrable (fun _ : ℝ => u 0 ^ 2) volume 0 L :=
    continuous_const.intervalIntegrable 0 L
  have hrhs_int : IntervalIntegrable
      (fun y : ℝ => 2 * u y ^ 2 + 2 * L * ∫ s in (0 : ℝ)..L, u' s ^ 2) volume 0 L :=
    (hint2_u.const_mul 2).add (continuous_const.intervalIntegrable 0 L)
  have hint_le := intervalIntegral.integral_mono_on hL.le hconst_int hrhs_int hpt
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hint2_u.const_mul 2) (continuous_const.intervalIntegrable 0 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hint_le
  simp only [smul_eq_mul, sub_zero] at hint_le
  have hdiv : L * u 0 ^ 2 ≤
      2 * (∫ s in (0 : ℝ)..L, u s ^ 2) + 2 * L * L * (∫ s in (0 : ℝ)..L, u' s ^ 2) := by
    linarith
  have hpos := div_le_div_of_nonneg_right hdiv hL.le
  have hL0 : L ≠ 0 := hL.ne'
  have hcalc1 : (L * u 0 ^ 2) / L = u 0 ^ 2 := by field_simp [hL0]
  have hcalc2 : (2 * (∫ s in (0 : ℝ)..L, u s ^ 2) +
        2 * L * L * (∫ s in (0 : ℝ)..L, u' s ^ 2)) / L =
      (2 / L) * (∫ s in (0 : ℝ)..L, u s ^ 2) +
        2 * L * (∫ s in (0 : ℝ)..L, u' s ^ 2) := by
    field_simp [hL0]
  rw [hcalc1, hcalc2] at hpos
  exact hpos

/-! ## B. 3D-box Sobolev H¹ norm -/

/-- Squared `H¹` norm on a closed 3D box `I`: `∫_I (u² + ∑ᵢ (∂ᵢu)²) dx`. -/
noncomputable def sobolevH1NormSq3D
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3)) : ℝ :=
  ∫ x in BoxIntegral.Box.Icc I, waveEnergy3DIntegrand u grad x

lemma sobolevH1NormSq3D_nonneg
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3)) :
    0 ≤ sobolevH1NormSq3D u grad I := by
  rw [sobolevH1NormSq3D]
  apply setIntegral_nonneg measurableSet_Icc
  intro x _
  rw [waveEnergy3DIntegrand]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma l2_le_sobolevH1_3D
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3))
    (hu : IntegrableOn (fun x => u x ^ 2) (BoxIntegral.Box.Icc I))
    (hg : IntegrableOn (fun x => ∑ i : Fin 3, grad x i ^ 2) (BoxIntegral.Box.Icc I)) :
    (∫ x in BoxIntegral.Box.Icc I, u x ^ 2) ≤ sobolevH1NormSq3D u grad I := by
  rw [sobolevH1NormSq3D]; simp only [waveEnergy3DIntegrand]
  rw [integral_add hu hg]
  have hnn : 0 ≤ ∫ x in BoxIntegral.Box.Icc I, ∑ i : Fin 3, grad x i ^ 2 := by
    apply setIntegral_nonneg measurableSet_Icc
    intro x _
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma grad_le_sobolevH1_3D
    (u : SpaceChart → ℝ) (grad : SpaceChart → SpaceChart) (I : BoxIntegral.Box (Fin 3))
    (hu : IntegrableOn (fun x => u x ^ 2) (BoxIntegral.Box.Icc I))
    (hg : IntegrableOn (fun x => ∑ i : Fin 3, grad x i ^ 2) (BoxIntegral.Box.Icc I)) :
    (∫ x in BoxIntegral.Box.Icc I, ∑ i : Fin 3, grad x i ^ 2) ≤
      sobolevH1NormSq3D u grad I := by
  rw [sobolevH1NormSq3D]; simp only [waveEnergy3DIntegrand]
  rw [integral_add hu hg]
  have hnn : 0 ≤ ∫ x in BoxIntegral.Box.Icc I, u x ^ 2 := by
    apply setIntegral_nonneg measurableSet_Icc
    intro x _
    exact sq_nonneg _
  linarith

end GeneralRelativity.InitialData
