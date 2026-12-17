/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Bianchi.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
import Mathlib.Tactic.Ring

/-!

# The contracted Bianchi identity and Einstein tensor conservation

## i. Overview

Contracting the general second Bianchi identity once with the inverse metric gives the contracted
Bianchi identity `∇^μ Ric_{μl} = ½ ∂_l R`. Contracting it a second time gives `∇^μ G_{μl} = 0`:
the Einstein tensor is divergence free identically. This module proves both statements for any
smooth coordinate metric in arbitrary dimension on the current `CoordinateMetric` and
`SpaceTime.deriv` API. It identifies the inverse-metric derivative through metric compatibility,
contracts the second Bianchi identity over its free indices, and uses the pair symmetry and
first-pair antisymmetry of the covariant Riemann tensor to move the inverse metric through the
coordinate derivatives.

## ii. Key results

- `deriv_ginvComp_christoffel` : the metric-compatible expression for the derivative of the
  inverse metric, `∂_a g^{ij} = -∑_c Γ^i_{ac} g^{cj} - ∑_c Γ^j_{ac} g^{ic}`.
- `sum_covDerivRiemann_ricci` : contracting the first index of the covariant Riemann derivative
  gives the covariant derivative of the Ricci components.
- `sum_ginv_riemann_ricci` : the double inverse-metric contraction of the mixed Riemann tensor
  equals the single contraction giving the Ricci components.
- `sum_ginv_covDerivRiemann_scalar`, `sum_ginv_covDerivRiemann_ricci_div` : the contractions of
  the remaining second-Bianchi terms reproduce the Ricci scalar derivative and Ricci divergence.
- `contracted_bianchi` : `∇^μ Ric_{μl} = ½ ∂_l R`.
- `covDiv_einstein_eq_zero` : `∇^μ G_{μl} = 0`.

## iii. Table of contents

- A. Differentiability and the contracted Ricci derivative
- B. Contractions of the second Bianchi identity
- C. The contracted Bianchi identity
- D. Einstein tensor conservation

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019,
  §3.2, pp. 72–73. [ref: Carroll1997]
* R. M. Wald, *General Relativity* (1984), Ch. 3. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]

-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime CoordinateMetric

namespace Bianchi

variable {d : ℕ}

/-!

## A. Differentiability and the contracted Ricci derivative

Differentiability of the coordinate Riemann, Ricci, and Ricci scalar fields, the
metric-compatible inverse-metric derivative, and the first contraction of the second Bianchi
identity to the covariant derivative of the Ricci components.

-/

/-- Differentiability of the Ricci components from `C²` Christoffel symbols. -/
lemma differentiableAt_ricciComp (C : CoordinateMetric d) {x : SpaceTime d}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (σ ν : Fin 1 ⊕ Fin d) :
    DifferentiableAt ℝ (fun y => C.ricciComp y σ ν) x := by
  have h : (fun y => C.ricciComp y σ ν) =
      fun y => ∑ ρ, C.riemannComp y ρ σ ρ ν := by
    funext y
    rfl
  rw [h]
  exact DifferentiableAt.fun_sum fun ρ _ =>
    differentiableAt_riemannComp C hΓC2 ρ σ ρ ν

/-- Differentiability of the Ricci scalar from a `C²` metric and `C²` Christoffel symbols in the
interior of the regular domain. -/
lemma differentiableAt_ricciScalar (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x) :
    DifferentiableAt ℝ (fun y => C.ricciScalar y) x := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hginvD : ∀ i j, DifferentiableAt ℝ (fun y => C.ginvComp y i j) x :=
    fun i j => C.ginvComp_differentiableAt hdom hgD i j
  have h : (fun y => C.ricciScalar y) =
      fun y => ∑ σ, ∑ ν, C.ginvComp y σ ν * C.ricciComp y σ ν := by
    funext y
    rfl
  rw [h]
  exact DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun ν _ =>
    (hginvD σ ν).mul (differentiableAt_ricciComp C hΓC2 σ ν)

/-- Contracting `ρ = μ` in `covDerivRiemann` yields `covDeriv2` of the Ricci components. -/
lemma sum_covDerivRiemann_ricci (C : CoordinateMetric d) {x : SpaceTime d}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (m σ l : Fin 1 ⊕ Fin d) :
    (∑ r, covDerivRiemann C x m r σ r l) =
      covDeriv2 C (fun y => C.ricciComp y) x m σ l := by
  simp only [covDerivRiemann, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpd : (∑ r, ∂_ m (fun y => C.riemannComp y r σ r l) x) =
      ∂_ m (fun y => C.ricciComp y σ l) x := by
    rw [show (fun y => C.ricciComp y σ l) =
        fun y => ∑ r, C.riemannComp y r σ r l from rfl]
    exact (SpaceTime.deriv_sum_at m (fun r y => C.riemannComp y r σ r l)
      (fun r => differentiableAt_riemannComp C hΓC2 r σ r l)).symm
  have hcancel :
      (∑ r, ∑ a, C.christoffel x r m a * C.riemannComp x a σ r l) =
      (∑ r, ∑ a, C.christoffel x a m r * C.riemannComp x r σ a l) := by
    rw [Finset.sum_comm]
  have hsig :
      (∑ r, ∑ a, C.christoffel x a m σ * C.riemannComp x r a r l) =
      (∑ a, C.christoffel x a m σ * C.ricciComp x a l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum]
    rfl
  have hl :
      (∑ r, ∑ a, C.christoffel x a m l * C.riemannComp x r σ r a) =
      (∑ a, C.christoffel x a m l * C.ricciComp x σ a) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum]
    rfl
  unfold covDeriv2
  rw [hpd, hcancel, hsig, hl]
  ring

/-- The metric-compatible derivative of the inverse metric components:
`∂_a g^{ij} = -∑_c Γ^i_{ac} g^{cj} - ∑_c Γ^j_{ac} g^{ic}`. -/
lemma deriv_ginvComp_christoffel (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (a i j : Fin 1 ⊕ Fin d) :
    ∂_ a (fun y => C.ginvComp y i j) x =
      -(∑ c, C.christoffel x i a c * C.ginvComp x c j)
        - ∑ c, C.christoffel x j a c * C.ginvComp x i c := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  rw [C.deriv_ginvComp hdom hgD a i j]
  have hcompat : ∀ ρ n, ∂_ a (fun y => C.gComp y ρ n) x =
      (∑ b, C.christoffel x b a ρ * C.gComp x b n)
        + ∑ b, C.christoffel x b a n * C.gComp x ρ b :=
    fun ρ n => C.metric_compatibility hx a ρ n
  simp_rw [hcompat]
  have hcontr1 : ∀ b : Fin 1 ⊕ Fin d,
      (∑ n, C.ginvComp x n j * C.gComp x b n) = if b = j then (1 : ℝ) else 0 := by
    intro b
    have h := C.sum_g_mul_ginv hx b j
    calc (∑ n, C.ginvComp x n j * C.gComp x b n)
        = ∑ n, C.gComp x b n * C.ginvComp x n j := by
          apply Finset.sum_congr rfl
          intro n _
          ring
      _ = if b = j then (1 : ℝ) else 0 := h
  have hcontr2 : ∀ b : Fin 1 ⊕ Fin d,
      (∑ ρ, C.ginvComp x i ρ * C.gComp x ρ b) = if i = b then (1 : ℝ) else 0 :=
    fun b => C.sum_ginv_mul_g hx i b
  have hA : (∑ ρ, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
      (∑ b, C.christoffel x b a ρ * C.gComp x b n))
      = ∑ ρ, C.christoffel x j a ρ * C.ginvComp x i ρ := by
    have hinner : ∀ ρ : Fin 1 ⊕ Fin d,
        (∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
            (∑ b, C.christoffel x b a ρ * C.gComp x b n))
          = C.ginvComp x i ρ * ∑ b, C.christoffel x b a ρ *
              (∑ n, C.ginvComp x n j * C.gComp x b n) := by
      intro ρ
      calc
        (∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
            (∑ b, C.christoffel x b a ρ * C.gComp x b n))
          = ∑ n, ∑ b, C.ginvComp x i ρ * C.ginvComp x n j *
              (C.christoffel x b a ρ * C.gComp x b n) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ b, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
              (C.christoffel x b a ρ * C.gComp x b n) := by
            rw [Finset.sum_comm]
        _ = ∑ b, C.ginvComp x i ρ * C.christoffel x b a ρ *
              (∑ n, C.ginvComp x n j * C.gComp x b n) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _
            ring
        _ = C.ginvComp x i ρ * ∑ b, C.christoffel x b a ρ *
              (∑ n, C.ginvComp x n j * C.gComp x b n) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
    calc
      (∑ ρ, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
          (∑ b, C.christoffel x b a ρ * C.gComp x b n))
        = ∑ ρ, C.ginvComp x i ρ * ∑ b, C.christoffel x b a ρ *
            (∑ n, C.ginvComp x n j * C.gComp x b n) := by
          apply Finset.sum_congr rfl
          intro ρ _
          exact hinner ρ
      _ = ∑ ρ, C.ginvComp x i ρ * ∑ b, C.christoffel x b a ρ *
            (if b = j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro ρ _
          rw [Finset.sum_congr rfl (fun b _ => by rw [hcontr1 b])]
      _ = ∑ ρ, C.ginvComp x i ρ * C.christoffel x j a ρ := by
          apply Finset.sum_congr rfl
          intro ρ _
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj
            simp [hbj]
          · intro hj
            exfalso
            exact hj (Finset.mem_univ j)
      _ = ∑ ρ, C.christoffel x j a ρ * C.ginvComp x i ρ := by
          apply Finset.sum_congr rfl
          intro ρ _
          ring
  have hB : (∑ ρ, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
      (∑ b, C.christoffel x b a n * C.gComp x ρ b))
      = ∑ n, C.christoffel x i a n * C.ginvComp x n j := by
    have hinner : ∀ n : Fin 1 ⊕ Fin d,
        (∑ ρ, C.ginvComp x i ρ * C.ginvComp x n j *
            (∑ b, C.christoffel x b a n * C.gComp x ρ b))
          = C.ginvComp x n j * ∑ b, C.christoffel x b a n *
              (∑ ρ, C.ginvComp x i ρ * C.gComp x ρ b) := by
      intro n
      calc
        (∑ ρ, C.ginvComp x i ρ * C.ginvComp x n j *
            (∑ b, C.christoffel x b a n * C.gComp x ρ b))
          = ∑ ρ, ∑ b, C.ginvComp x i ρ * C.ginvComp x n j *
              (C.christoffel x b a n * C.gComp x ρ b) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ b, ∑ ρ, C.ginvComp x i ρ * C.ginvComp x n j *
              (C.christoffel x b a n * C.gComp x ρ b) := by
            rw [Finset.sum_comm]
        _ = ∑ b, C.ginvComp x n j * C.christoffel x b a n *
              (∑ ρ, C.ginvComp x i ρ * C.gComp x ρ b) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ρ _
            ring
        _ = C.ginvComp x n j * ∑ b, C.christoffel x b a n *
              (∑ ρ, C.ginvComp x i ρ * C.gComp x ρ b) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
    calc
      (∑ ρ, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
          (∑ b, C.christoffel x b a n * C.gComp x ρ b))
        = ∑ n, C.ginvComp x n j * ∑ b, C.christoffel x b a n *
            (∑ ρ, C.ginvComp x i ρ * C.gComp x ρ b) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n _
          exact hinner n
      _ = ∑ n, C.ginvComp x n j * ∑ b, C.christoffel x b a n *
            (if i = b then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_congr rfl (fun b _ => by rw [hcontr2 b])]
      _ = ∑ n, C.ginvComp x n j * C.christoffel x i a n := by
          apply Finset.sum_congr rfl
          intro n _
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi
            simp [Ne.symm hbi]
          · intro hi
            exfalso
            exact hi (Finset.mem_univ i)
      _ = ∑ n, C.christoffel x i a n * C.ginvComp x n j := by
          apply Finset.sum_congr rfl
          intro n _
          ring
  have hsplit : (∑ ρ, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
      ((∑ b, C.christoffel x b a ρ * C.gComp x b n)
        + ∑ b, C.christoffel x b a n * C.gComp x ρ b)) =
      (∑ ρ, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
          (∑ b, C.christoffel x b a ρ * C.gComp x b n))
        + ∑ ρ, ∑ n, C.ginvComp x i ρ * C.ginvComp x n j *
          (∑ b, C.christoffel x b a n * C.gComp x ρ b) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hA, hB]
  ring

/-!

## B. Contractions of the second Bianchi identity

The second Bianchi identity is contracted against the inverse metric in its three cyclic terms.
The first contraction gives the covariant derivative of the Ricci components; the remaining two
give the Ricci divergence and minus the Ricci scalar derivative.

-/

/-- The three contracted second Bianchi terms sum to zero pointwise. -/
lemma sum_covDerivRiemann_second_bianchi (C : CoordinateMetric d) {x : SpaceTime d}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (l : Fin 1 ⊕ Fin d) :
    (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x m r σ r l)
      + (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x r r σ l m)
      + (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x l r σ m r) = 0 := by
  have hpt : ∀ m σ r : Fin 1 ⊕ Fin d,
      covDerivRiemann C x m r σ r l
        + covDerivRiemann C x r r σ l m
        + covDerivRiemann C x l r σ m r = 0 :=
    fun m σ r => second_bianchi C hΓC2 m r σ r l
  calc
    (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x m r σ r l)
      + (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x r r σ l m)
      + (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x l r σ m r)
        = ∑ m, ∑ σ, C.ginvComp x m σ * ∑ r,
            (covDerivRiemann C x m r σ r l
              + covDerivRiemann C x r r σ l m
              + covDerivRiemann C x l r σ m r) := by
          simp_rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          apply Finset.sum_eq_zero
          intro σ _
          rw [Finset.sum_eq_zero (fun r _ => hpt m σ r), mul_zero]

/-- Contracting the first second-Bianchi term with the inverse metric gives the covariant
divergence of the Ricci components. -/
lemma sum_ginv_covDerivRiemann_ricci (C : CoordinateMetric d) {x : SpaceTime d}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (l : Fin 1 ⊕ Fin d) :
    (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x m r σ r l) =
      covDiv2 C (fun y => C.ricciComp y) x l := by
  unfold covDiv2
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro σ _
  rw [sum_covDerivRiemann_ricci C hΓC2 m σ l]

/-- Contracting the third second-Bianchi term gives minus the coordinate derivative of the Ricci
scalar. -/
lemma sum_ginv_covDerivRiemann_scalar (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (hInvUp : ∀ a i j, ∂_ a (fun y => C.ginvComp y i j) x =
      -(∑ c, C.christoffel x i a c * C.ginvComp x c j)
        - ∑ c, C.christoffel x j a c * C.ginvComp x i c)
    (l : Fin 1 ⊕ Fin d) :
    (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x l r σ m r) =
      -∂_ l (fun y => C.ricciScalar y) x := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hginvD : ∀ i j, DifferentiableAt ℝ (fun y => C.ginvComp y i j) x :=
    fun i j => C.ginvComp_differentiableAt hdom hgD i j
  have hRicD : ∀ σ ν, DifferentiableAt ℝ (fun y => C.ricciComp y σ ν) x :=
    fun σ ν => differentiableAt_ricciComp C hΓC2 σ ν
  have hpdS : ∂_ l (fun y => C.ricciScalar y) x =
      ∑ m, ∑ σ, (∂_ l (fun y => C.ginvComp y m σ) x * C.ricciComp x m σ
        + C.ginvComp x m σ * ∂_ l (fun y => C.ricciComp y m σ) x) := by
    rw [show (fun y => C.ricciScalar y) =
        fun y => ∑ m, ∑ σ, C.ginvComp y m σ * C.ricciComp y m σ from rfl]
    rw [SpaceTime.deriv_sum_at l
      (fun m y => ∑ σ, C.ginvComp y m σ * C.ricciComp y m σ)
      (fun m => DifferentiableAt.fun_sum fun σ _ => (hginvD m σ).mul (hRicD m σ))]
    apply Finset.sum_congr rfl
    intro m _
    rw [SpaceTime.deriv_sum_at l
      (fun σ y => C.ginvComp y m σ * C.ricciComp y m σ)
      (fun σ => (hginvD m σ).mul (hRicD m σ))]
    apply Finset.sum_congr rfl
    intro σ _
    exact SpaceTime.deriv_mul_at l (f := fun y => C.ginvComp y m σ)
      (g := fun y => C.ricciComp y m σ) (hginvD m σ) (hRicD m σ)
  have hric_neg : ∀ m σ : Fin 1 ⊕ Fin d,
      (∑ r, covDerivRiemann C x l r σ m r) =
        -covDeriv2 C (fun y => C.ricciComp y) x l σ m := by
    intro m σ
    have hskew_cov : ∀ r, covDerivRiemann C x l r σ m r =
        -covDerivRiemann C x l r σ r m := by
      intro r
      have hpd_skew : ∂_ l (fun y => C.riemannComp y r σ m r) x =
          -∂_ l (fun y => C.riemannComp y r σ r m) x := by
        have hneg : (fun y => C.riemannComp y r σ m r) =ᶠ[nhds x]
            fun y => -C.riemannComp y r σ r m :=
          Filter.Eventually.of_forall fun y => C.riemannComp_skew_last y r σ m r
        rw [SpaceTime.deriv_congr_nhds l hneg, SpaceTime.deriv_neg_at]
      unfold covDerivRiemann
      rw [hpd_skew]
      have h1 : ∀ a, C.riemannComp x a σ m r = -C.riemannComp x a σ r m :=
        fun a => C.riemannComp_skew_last x a σ m r
      have h2 : ∀ a, C.riemannComp x r a m r = -C.riemannComp x r a r m :=
        fun a => C.riemannComp_skew_last x r a m r
      have h3 : ∀ a, C.riemannComp x r σ a r = -C.riemannComp x r σ r a :=
        fun a => C.riemannComp_skew_last x r σ a r
      have h4 : ∀ a, C.riemannComp x r σ m a = -C.riemannComp x r σ a m :=
        fun a => C.riemannComp_skew_last x r σ m a
      simp_rw [h1, h2, h3, h4, mul_neg, Finset.sum_neg_distrib]
      ring
    simp_rw [hskew_cov, Finset.sum_neg_distrib,
      sum_covDerivRiemann_ricci C hΓC2 l σ m]
  simp_rw [hric_neg, mul_neg, Finset.sum_neg_distrib]
  rw [hpdS]
  congr 1
  have hginv0 : ∀ a b, C.ginvComp x a b = C.ginvComp x b a :=
    fun a b => C.ginvComp_symm (mem_of_mem_nhds hdom) a b
  have hmain :
      (∑ m, ∑ σ, C.ginvComp x m σ * covDeriv2 C (fun y => C.ricciComp y) x l σ m) =
      (∑ m, ∑ σ, (∂_ l (fun y => C.ginvComp y m σ) x * C.ricciComp x σ m
        + C.ginvComp x m σ * ∂_ l (fun y => C.ricciComp y σ m) x)) := by
    simp only [covDeriv2, mul_sub, Finset.sum_sub_distrib, hInvUp]
    have hA :
        (∑ m, ∑ σ, C.ginvComp x m σ * ∑ a, C.christoffel x a l σ
          * C.ricciComp x a m) =
        (∑ m, ∑ σ, (∑ c, C.christoffel x σ l c * C.ginvComp x m c)
          * C.ricciComp x σ m) := by
      apply Finset.sum_congr rfl
      intro m _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hB :
        (∑ m, ∑ σ, C.ginvComp x m σ * ∑ a, C.christoffel x a l m
          * C.ricciComp x σ a) =
        (∑ m, ∑ σ, (∑ c, C.christoffel x m l c * C.ginvComp x c σ)
          * C.ricciComp x σ m) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro c _
      rw [hginv0 c σ]
      ring
    have hsplit :
        (∑ m, ∑ σ, ((-(∑ c, C.christoffel x m l c * C.ginvComp x c σ)
          - ∑ c, C.christoffel x σ l c * C.ginvComp x m c)
            * C.ricciComp x σ m
          + C.ginvComp x m σ
            * ∂_ l (fun y => C.ricciComp y σ m) x)) =
        (∑ m, ∑ σ, C.ginvComp x m σ
          * ∂_ l (fun y => C.ricciComp y σ m) x)
          - (∑ m, ∑ σ, (∑ c, C.christoffel x σ l c * C.ginvComp x m c)
            * C.ricciComp x σ m)
          - (∑ m, ∑ σ, (∑ c, C.christoffel x m l c * C.ginvComp x c σ)
            * C.ricciComp x σ m) := by
      simp_rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    rw [hsplit, ← hA, ← hB]
  rw [hmain]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro σ _
  have hginvSymmEv : ∀ᶠ y in nhds x, ∀ a b, C.ginvComp y a b = C.ginvComp y b a :=
    Filter.Eventually.mono hdom fun y hy a b => C.ginvComp_symm hy a b
  have hpd_g_sym : ∂_ l (fun y => C.ginvComp y σ m) x =
      ∂_ l (fun y => C.ginvComp y m σ) x :=
    SpaceTime.deriv_congr_nhds l (hginvSymmEv.mono fun y hy => hy σ m)
  rw [hpd_g_sym, hginv0 σ m]

/-- The double inverse-metric contraction of the mixed Riemann components equals the single
contraction giving the Ricci components near `x`. -/
lemma sum_ginv_riemann_ricci (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    ∀ r a : Fin 1 ⊕ Fin d,
    (fun y => ∑ m, ∑ σ, C.ginvComp y m σ * C.riemannComp y r σ a m) =ᶠ[nhds x]
      fun y => ∑ m, C.ginvComp y r m * C.ricciComp y m a := by
  intro r a
  have hC2_ev : ∀ᶠ y in nhds x, ∀ i j, ContDiffAt ℝ 2 (fun z => C.gComp z i j) y := by
    have hall : ∀ i j : Fin 1 ⊕ Fin d, ∀ᶠ y in nhds x,
        ContDiffAt ℝ 2 (fun z => C.gComp z i j) y := by
      intro i j
      obtain ⟨u, hu, h'u⟩ := (hgC2 i j).contDiffOn (m := 2) le_rfl (by simp)
      rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, xv⟩
      filter_upwards [v_open.mem_nhds xv] with y hy
      exact (h'u.mono vu y hy).contDiffAt (v_open.mem_nhds hy)
    exact Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => hall i j
  have hdom_ev : ∀ᶠ y in nhds x, C.domain ∈ nhds y := by
    obtain ⟨u, hu, uopen, hxu⟩ := mem_nhds_iff.mp hdom
    filter_upwards [uopen.mem_nhds hxu] with y hy
    exact Filter.mem_of_superset (uopen.mem_nhds hy) hu
  filter_upwards [hdom_ev, hC2_ev] with y hdom_y hC2_y
  have hx_y : y ∈ C.domain := mem_of_mem_nhds hdom_y
  have hinner_skew : ∀ α : Fin 1 ⊕ Fin d,
      (∑ m, ∑ σ, C.ginvComp y m σ * C.covariantRiemannComp y α σ a m) =
        -(∑ m, C.riemannComp y m α a m) := by
    intro α
    have hskew : ∀ m σ : Fin 1 ⊕ Fin d, C.covariantRiemannComp y α σ a m =
        -C.covariantRiemannComp y σ α a m :=
      fun m σ => C.covariantRiemannComp_skew_first hdom_y hC2_y α σ a m
    calc
      (∑ m, ∑ σ, C.ginvComp y m σ * C.covariantRiemannComp y α σ a m)
        = ∑ m, ∑ σ, C.ginvComp y m σ * (-C.covariantRiemannComp y σ α a m) := by
          simp_rw [hskew]
      _ = -(∑ m, ∑ σ, C.ginvComp y m σ *
          C.covariantRiemannComp y σ α a m) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
      _ = -(∑ m, C.riemannComp y m α a m) := by
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          have hcontract : (∑ σ, C.ginvComp y m σ *
              C.covariantRiemannComp y σ α a m) = C.riemannComp y m α a m := by
            simp_rw [C.covariantRiemannComp_formula]
            calc
              (∑ σ, C.ginvComp y m σ *
                  ∑ β, C.gComp y σ β * C.riemannComp y β α a m)
                = ∑ σ, ∑ β, C.ginvComp y m σ * C.gComp y σ β *
                    C.riemannComp y β α a m := by
                  apply Finset.sum_congr rfl
                  intro σ _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro β _
                  ring
              _ = ∑ β, (∑ σ, C.ginvComp y m σ * C.gComp y σ β) *
                    C.riemannComp y β α a m := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro β _
                  rw [Finset.sum_mul]
              _ = ∑ β, (if m = β then (1 : ℝ) else 0) *
                    C.riemannComp y β α a m := by
                  apply Finset.sum_congr rfl
                  intro β _
                  rw [C.sum_ginv_mul_g hx_y m β]
              _ = C.riemannComp y m α a m := by
                  simp
          rw [hcontract]
  have hskew_sum : ∀ α : Fin 1 ⊕ Fin d,
      -(∑ m, C.riemannComp y m α a m) = ∑ m, C.riemannComp y m α m a := by
    intro α
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [C.riemannComp_skew_last]
    ring
  have hreorder :
      (∑ m, ∑ σ, C.ginvComp y m σ *
          ∑ α, C.ginvComp y r α * C.covariantRiemannComp y α σ a m)
        = ∑ α, C.ginvComp y r α *
          ∑ m, ∑ σ, C.ginvComp y m σ * C.covariantRiemannComp y α σ a m := by
    calc
      (∑ m, ∑ σ, C.ginvComp y m σ *
          ∑ α, C.ginvComp y r α * C.covariantRiemannComp y α σ a m)
        = ∑ m, ∑ σ, ∑ α, C.ginvComp y m σ *
            (C.ginvComp y r α * C.covariantRiemannComp y α σ a m) := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.mul_sum]
      _ = ∑ m, ∑ α, ∑ σ, C.ginvComp y m σ *
            (C.ginvComp y r α * C.covariantRiemannComp y α σ a m) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_comm]
      _ = ∑ α, ∑ m, ∑ σ, C.ginvComp y m σ *
            (C.ginvComp y r α * C.covariantRiemannComp y α σ a m) := by
          rw [Finset.sum_comm]
      _ = ∑ α, C.ginvComp y r α *
          ∑ m, ∑ σ, C.ginvComp y m σ * C.covariantRiemannComp y α σ a m := by
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          ring
  calc
    (∑ m, ∑ σ, C.ginvComp y m σ * C.riemannComp y r σ a m)
      = ∑ m, ∑ σ, C.ginvComp y m σ *
          ∑ α, C.ginvComp y r α * C.covariantRiemannComp y α σ a m := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro σ _
          rw [C.riemannComp_eq_sum_ginvComp_covariantRiemannComp hx_y r σ a m]
    _ = ∑ α, C.ginvComp y r α *
          ∑ m, ∑ σ, C.ginvComp y m σ * C.covariantRiemannComp y α σ a m := hreorder
    _ = ∑ α, C.ginvComp y r α * (-(∑ m, C.riemannComp y m α a m)) := by
          apply Finset.sum_congr rfl
          intro α _
          rw [hinner_skew α]
    _ = ∑ α, C.ginvComp y r α * (∑ m, C.riemannComp y m α m a) := by
          apply Finset.sum_congr rfl
          intro α _
          rw [hskew_sum α]
    _ = ∑ α, C.ginvComp y r α * C.ricciComp y α a := by
          apply Finset.sum_congr rfl
          intro α _
          rw [show (∑ m, C.riemannComp y m α m a) = C.ricciComp y α a from rfl]
    _ = ∑ m, C.ginvComp y r m * C.ricciComp y m a := rfl

/-- Contracting the second second-Bianchi term with the inverse metric gives the covariant
 divergence of the Ricci components. -/
lemma sum_ginv_covDerivRiemann_ricci_div (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (hRcontract_nhds : ∀ r a : Fin 1 ⊕ Fin d,
      (fun y => ∑ m, ∑ σ, C.ginvComp y m σ * C.riemannComp y r σ a m) =ᶠ[nhds x]
        fun y => ∑ m, C.ginvComp y r m * C.ricciComp y m a)
    (hInvUp : ∀ a i j : Fin 1 ⊕ Fin d,
      ∂_ a (fun y => C.ginvComp y i j) x =
      -(∑ c, C.christoffel x i a c * C.ginvComp x c j)
        - ∑ c, C.christoffel x j a c * C.ginvComp x i c)
    (l : Fin 1 ⊕ Fin d) :
    (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x r r σ l m) =
      covDiv2 C (fun y => C.ricciComp y) x l := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hginvD : ∀ i j, DifferentiableAt ℝ (fun y => C.ginvComp y i j) x :=
    fun i j => C.ginvComp_differentiableAt hdom hgD i j
  have hRD : ∀ ρ σ μ ν, DifferentiableAt ℝ (fun y => C.riemannComp y ρ σ μ ν) x :=
    fun ρ σ μ ν => differentiableAt_riemannComp C hΓC2 ρ σ μ ν
  have hRicD : ∀ σ ν, DifferentiableAt ℝ (fun y => C.ricciComp y σ ν) x :=
    fun σ ν => differentiableAt_ricciComp C hΓC2 σ ν
  have hginv0 : ∀ a b, C.ginvComp x a b = C.ginvComp x b a :=
    fun a b => C.ginvComp_symm (mem_of_mem_nhds hdom) a b
  have hstep : ∀ r,
      (∑ m, ∑ σ, C.ginvComp x m σ * covDerivRiemann C x r r σ l m) =
        ∂_ r (fun y => ∑ m, ∑ σ, C.ginvComp y m σ * C.riemannComp y r σ l m) x
        + ∑ a, C.christoffel x r r a *
            (∑ m, ∑ σ, C.ginvComp x m σ * C.riemannComp x a σ l m)
        - ∑ a, C.christoffel x a r l *
            (∑ m, ∑ σ, C.ginvComp x m σ * C.riemannComp x r σ a m) := by
    intro r
    have hpd_lhs :
        ∂_ r (fun y => ∑ m, ∑ σ, C.ginvComp y m σ * C.riemannComp y r σ l m) x =
          ∑ m, ∑ σ, (∂_ r (fun y => C.ginvComp y m σ) x
            * C.riemannComp x r σ l m
            + C.ginvComp x m σ
              * ∂_ r (fun y => C.riemannComp y r σ l m) x) := by
      rw [SpaceTime.deriv_sum_at r
        (fun m y => ∑ σ, C.ginvComp y m σ * C.riemannComp y r σ l m)
        (fun m => DifferentiableAt.fun_sum fun σ _ => (hginvD m σ).mul (hRD r σ l m))]
      apply Finset.sum_congr rfl
      intro m _
      rw [SpaceTime.deriv_sum_at r
        (fun σ y => C.ginvComp y m σ * C.riemannComp y r σ l m)
        (fun σ => (hginvD m σ).mul (hRD r σ l m))]
      apply Finset.sum_congr rfl
      intro σ _
      exact SpaceTime.deriv_mul_at r (f := fun y => C.ginvComp y m σ)
        (g := fun y => C.riemannComp y r σ l m) (hginvD m σ) (hRD r σ l m)
    have hsplit :
        (∑ m, ∑ σ, ((∂_ r (fun y => C.ginvComp y m σ) x)
          * C.riemannComp x r σ l m
          + C.ginvComp x m σ * ∂_ r (fun y => C.riemannComp y r σ l m) x)) =
        (∑ m, ∑ σ, C.ginvComp x m σ
          * ∂_ r (fun y => C.riemannComp y r σ l m) x)
          - (∑ m, ∑ σ, (∑ c, C.christoffel x σ r c * C.ginvComp x m c) *
              C.riemannComp x r σ l m)
          - (∑ m, ∑ σ, (∑ c, C.christoffel x m r c * C.ginvComp x c σ) *
              C.riemannComp x r σ l m) := by
      simp_rw [hInvUp]
      have heach : ∀ m σ,
          (-(∑ c, C.christoffel x m r c * C.ginvComp x c σ)
            - ∑ c, C.christoffel x σ r c * C.ginvComp x m c) * C.riemannComp x r σ l m
            + C.ginvComp x m σ * ∂_ r (fun y => C.riemannComp y r σ l m) x =
          C.ginvComp x m σ * ∂_ r (fun y => C.riemannComp y r σ l m) x
            - (∑ c, C.christoffel x σ r c * C.ginvComp x m c) * C.riemannComp x r σ l m
            - (∑ c, C.christoffel x m r c * C.ginvComp x c σ) * C.riemannComp x r σ l m := by
        intro m σ; ring
      have hstep_sum :
          (∑ m, ∑ σ,
            ((-(∑ c, C.christoffel x m r c * C.ginvComp x c σ)
              - ∑ c, C.christoffel x σ r c * C.ginvComp x m c) * C.riemannComp x r σ l m
              + C.ginvComp x m σ
                * ∂_ r (fun y => C.riemannComp y r σ l m) x)) =
          ∑ m, ∑ σ,
            (C.ginvComp x m σ * ∂_ r (fun y => C.riemannComp y r σ l m) x
              - (∑ c, C.christoffel x σ r c * C.ginvComp x m c) * C.riemannComp x r σ l m
              - (∑ c, C.christoffel x m r c * C.ginvComp x c σ) * C.riemannComp x r σ l m) := by
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro σ _
        exact heach m σ
      rw [hstep_sum]
      simp_rw [Finset.sum_sub_distrib]
    rw [hpd_lhs, hsplit]
    simp only [covDerivRiemann, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hA :
        (∑ m, ∑ σ, C.ginvComp x m σ * ∑ a, C.christoffel x r r a
          * C.riemannComp x a σ l m) =
        (∑ a, C.christoffel x r r a * ∑ m, ∑ σ, C.ginvComp x m σ
          * C.riemannComp x a σ l m) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    have hB :
        (∑ m, ∑ σ, C.ginvComp x m σ * ∑ a, C.christoffel x a r l
          * C.riemannComp x r σ a m) =
        (∑ a, C.christoffel x a r l * ∑ m, ∑ σ, C.ginvComp x m σ
          * C.riemannComp x r σ a m) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    have hC :
        (∑ m, ∑ σ, C.ginvComp x m σ * ∑ a, C.christoffel x a r σ
          * C.riemannComp x r a l m) =
        (∑ m, ∑ σ, (∑ c, C.christoffel x σ r c * C.ginvComp x m c) *
          C.riemannComp x r σ l m) := by
      apply Finset.sum_congr rfl
      intro m _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro c _
      rw [hginv0 m c]
      ring
    have hD :
        (∑ m, ∑ σ, C.ginvComp x m σ * ∑ a, C.christoffel x a r m
          * C.riemannComp x r σ l a) =
        (∑ m, ∑ σ, (∑ c, C.christoffel x m r c * C.ginvComp x c σ) *
          C.riemannComp x r σ l m) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro c _
      rw [hginv0 c σ]
      ring
    rw [hA, hB, hC, hD]
    ring
  have hreord :
      (∑ m, ∑ σ, C.ginvComp x m σ * ∑ r, covDerivRiemann C x r r σ l m) =
      ∑ r, ∑ m, ∑ σ, C.ginvComp x m σ * covDerivRiemann C x r r σ l m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  rw [hreord]
  simp_rw [hstep]
  have hstep2 : ∀ r,
      ∂_ r (fun y => ∑ m, ∑ σ, C.ginvComp y m σ * C.riemannComp y r σ l m) x
        + (∑ a, C.christoffel x r r a *
            ∑ m, ∑ σ, C.ginvComp x m σ * C.riemannComp x a σ l m)
        - (∑ a, C.christoffel x a r l *
            ∑ m, ∑ σ, C.ginvComp x m σ * C.riemannComp x r σ a m) =
      ∑ m, C.ginvComp x r m * covDeriv2 C (fun y => C.ricciComp y) x r m l := by
    intro r
    rw [SpaceTime.deriv_congr_nhds r (hRcontract_nhds r l)]
    simp_rw [(hRcontract_nhds _ l).self_of_nhds, (hRcontract_nhds r _).self_of_nhds]
    rw [SpaceTime.deriv_sum_at r
      (fun m y => C.ginvComp y r m * C.ricciComp y m l)
      (fun m => (hginvD r m).mul (hRicD m l))]
    have hpm : ∀ m, ∂_ r (fun y => C.ginvComp y r m
      * C.ricciComp y m l) x =
        ∂_ r (fun y => C.ginvComp y r m) x * C.ricciComp x m l
          + C.ginvComp x r m * ∂_ r (fun y => C.ricciComp y m l) x :=
      fun m => SpaceTime.deriv_mul_at r (f := fun y => C.ginvComp y r m)
        (g := fun y => C.ricciComp y m l) (hginvD r m) (hRicD m l)
    simp_rw [hpm, hInvUp]
    simp only [covDeriv2, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hX :
        (∑ a, C.christoffel x r r a * ∑ m, C.ginvComp x a m
          * C.ricciComp x m l) =
        (∑ m, (∑ c, C.christoffel x r r c * C.ginvComp x c m)
          * C.ricciComp x m l) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hY :
        (∑ m, C.ginvComp x r m * ∑ a, C.christoffel x a r m
          * C.ricciComp x a l) =
        (∑ m, (∑ c, C.christoffel x m r c * C.ginvComp x r c)
          * C.ricciComp x m l) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hZ :
        (∑ a, C.christoffel x a r l * ∑ m, C.ginvComp x r m
          * C.ricciComp x m a) =
        (∑ m, C.ginvComp x r m * ∑ a, C.christoffel x a r l
          * C.ricciComp x m a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hsplit :
        (∑ m, (-(∑ c, C.christoffel x r r c * C.ginvComp x c m)
          - ∑ c, C.christoffel x m r c * C.ginvComp x r c)
            * C.ricciComp x m l) =
        -(∑ m, (∑ c, C.christoffel x r r c * C.ginvComp x c m)
          * C.ricciComp x m l)
          - (∑ m, (∑ c, C.christoffel x m r c * C.ginvComp x r c)
            * C.ricciComp x m l) := by
      have hm : ∀ m,
          (-(∑ c, C.christoffel x r r c * C.ginvComp x c m)
            - ∑ c, C.christoffel x m r c * C.ginvComp x r c)
              * C.ricciComp x m l =
          -((∑ c, C.christoffel x r r c * C.ginvComp x c m)
            * C.ricciComp x m l)
            - (∑ c, C.christoffel x m r c * C.ginvComp x r c)
              * C.ricciComp x m l := by
        intro m; ring
      simp_rw [hm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hsplit, hX, hY, hZ]
    ring
  simp_rw [hstep2]
  rfl

/-!

## C. The contracted Bianchi identity

Contracting the second Bianchi identity with the inverse metric turns the Ricci divergence into
half the coordinate derivative of the Ricci scalar.

-/

/-- **General contracted Bianchi identity**: `∇^μ Ric_{μl} = ½ ∂_l R` for a smooth coordinate
metric in arbitrary dimension. -/
lemma contracted_bianchi (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (l : Fin 1 ⊕ Fin d) :
    covDiv2 C (fun y => C.ricciComp y) x l =
      (1 / 2) * ∂_ l (fun y => C.ricciScalar y) x := by
  have hInvUp : ∀ a i j : Fin 1 ⊕ Fin d,
      ∂_ a (fun y => C.ginvComp y i j) x =
      -(∑ c, C.christoffel x i a c * C.ginvComp x c j)
        - ∑ c, C.christoffel x j a c * C.ginvComp x i c :=
    fun a i j => deriv_ginvComp_christoffel C hdom hgC2 a i j
  have hBsum := sum_covDerivRiemann_second_bianchi C hΓC2 l
  have hT1 := sum_ginv_covDerivRiemann_ricci C hΓC2 l
  have hT3 := sum_ginv_covDerivRiemann_scalar C hdom hgC2 hΓC2 hInvUp l
  have hT2 := sum_ginv_covDerivRiemann_ricci_div C hdom hgC2 hΓC2
    (sum_ginv_riemann_ricci C hdom hgC2) hInvUp l
  rw [hT1, hT2, hT3] at hBsum
  linarith

/-!

## D. Einstein tensor conservation

The contracted Bianchi identity and metric compatibility imply that the divergence of the
Einstein tensor vanishes identically.

-/

/-- **General Einstein tensor conservation**: `∇^μ G_{μl} = 0` for a smooth coordinate metric in
arbitrary dimension, proved from the contracted Bianchi identity and metric compatibility. -/
lemma covDiv_einstein_eq_zero (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (l : Fin 1 ⊕ Fin d) :
    covDiv2 C (fun y => C.einsteinComp y) x l = 0 := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hRicD : ∀ σ ν, DifferentiableAt ℝ (fun y => C.ricciComp y σ ν) x :=
    fun σ ν => differentiableAt_ricciComp C hΓC2 σ ν
  have hSD : DifferentiableAt ℝ (fun y => C.ricciScalar y) x :=
    differentiableAt_ricciScalar C hdom hgC2 hΓC2
  have hcd : ∀ μ ν : Fin 1 ⊕ Fin d,
      covDeriv2 C (fun y => C.einsteinComp y) x μ ν l =
        covDeriv2 C (fun y => C.ricciComp y) x μ ν l
          - (1 / 2) * ∂_ μ (fun y => C.ricciScalar y) x * C.gComp x ν l := by
    intro μ ν
    unfold covDeriv2
    simp only [CoordinateMetric.einsteinComp_def]
    have hsub := SpaceTime.deriv_sub_at μ
      (f := fun y => C.ricciComp y ν l)
      (g := fun y => (1 / 2 : ℝ) * C.ricciScalar y * C.gComp y ν l)
      (hRicD ν l) ((hSD.const_mul (1 / 2 : ℝ)).mul (hgD ν l))
    have hmul := SpaceTime.deriv_mul_at μ
      (f := fun y => (1 / 2 : ℝ) * C.ricciScalar y)
      (g := fun y => C.gComp y ν l) (hSD.const_mul (1 / 2 : ℝ)) (hgD ν l)
    have hcmul : ∂_ μ (fun y => (1 / 2 : ℝ) * C.ricciScalar y) x =
        (1 / 2) * ∂_ μ (fun y => C.ricciScalar y) x :=
      SpaceTime.deriv_const_mul_at μ (1 / 2 : ℝ) hSD
    have hmc := C.metric_compatibility hx μ ν l
    rw [hsub, hmul, hcmul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 :
        (∑ a, C.christoffel x a μ ν * ((1 / 2) * C.ricciScalar x
          * C.gComp x a l)) =
        (1 / 2) * C.ricciScalar x * ∑ a, C.christoffel x a μ ν * C.gComp x a l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have h2 :
        (∑ a, C.christoffel x a μ l * ((1 / 2) * C.ricciScalar x
          * C.gComp x ν a)) =
        (1 / 2) * C.ricciScalar x * ∑ a, C.christoffel x a μ l * C.gComp x ν a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [h1, h2]
    linear_combination -((1 / 2) * C.ricciScalar x) * hmc
  have hdiv :
      covDiv2 C (fun y => C.einsteinComp y) x l =
        covDiv2 C (fun y => C.ricciComp y) x l
          - (1 / 2) * ∂_ l (fun y => C.ricciScalar y) x := by
    unfold covDiv2
    simp_rw [hcd, mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      (∑ μ, ∑ ν, C.ginvComp x μ ν * ((1 / 2)
        * ∂_ μ (fun y => C.ricciScalar y) x * C.gComp x ν l))
          = ∑ μ, (1 / 2)
            * ∂_ μ (fun y => C.ricciScalar y) x
            * (∑ ν, C.ginvComp x μ ν * C.gComp x ν l) := by
            apply Finset.sum_congr rfl
            intro μ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ν _
            ring
      _ = (1 / 2) * ∂_ l (fun y => C.ricciScalar y) x := by
            have hcontr : ∀ μ : Fin 1 ⊕ Fin d,
                (∑ ν, C.ginvComp x μ ν * C.gComp x ν l) =
                  if μ = l then (1 : ℝ) else 0 := fun μ => C.sum_ginv_mul_g hx μ l
            simp_rw [hcontr]
            simp
  rw [hdiv, contracted_bianchi C hdom hgC2 hΓC2 l]
  ring

end Bianchi

end GeneralRelativity
