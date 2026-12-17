/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.CovariantRiemann
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.Ring

/-!

# Covariant derivatives and the second Bianchi identity

## i. Overview

This module ports the general Bianchi calculus for a smooth coordinate metric to the current
`CoordinateMetric` and `SpaceTime.deriv` API. It defines covariant derivatives of covariant
`(0, 2)` component fields, the mixed-index Riemann tensor, and their divergences, then proves the
general second Bianchi identity `∇_l R^ρ_{σμν} + ∇_μ R^ρ_{σνl} + ∇_ν R^ρ_{σlμ} = 0` in arbitrary
dimension without normal coordinates. The algebraic core is isolated in `second_bianchi_of`, so
the analytic input is only the product rule, Schwarz symmetry of mixed partial derivatives, and
the component formula for the coordinate Riemann tensor. Metric compatibility and the algebraic
first Bianchi identity live in `CoordinateMetric.Christoffel`, `CoordinateMetric.Riemann`, and
`CoordinateMetric.CovariantRiemann`.

## ii. Key results

- `covDeriv2`, `covDeriv2Up`, `covDerivRiemann`, `covDiv2` : component covariant derivatives and
  divergence for a `CoordinateMetric`.
- `second_bianchi_of` : the algebraic core of the second Bianchi identity, parameterised by
  Christoffel symbols and their first and second partial derivatives.
- `deriv_riemannComp_eq` : the coordinate derivative of the Riemann components in terms of
  Christoffel derivatives and products.
- `second_bianchi` : the general second Bianchi identity in arbitrary coordinates and dimension.

## iii. Table of contents

- A. Covariant derivatives and divergence
- B. Algebraic core of the second Bianchi identity
- C. The second Bianchi identity for a coordinate metric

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

## A. Covariant derivatives and divergence

Component covariant derivatives for a coordinate metric on `SpaceTime d`, using the
Christoffel symbols `CoordinateMetric.christoffel` and the spacetime partial derivative `∂_`.

-/

/-- Covariant derivative of a `(0, 2)` component field:
`∇_l T_{ij} = ∂_l T_{ij} - Γ^a_{li} T_{aj} - Γ^a_{lj} T_{ia}`. -/
noncomputable def covDeriv2 (C : CoordinateMetric d)
    (T : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (l i j : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ l (fun y => T y i j) x
    - ∑ a, C.christoffel x a l i * T x a j
    - ∑ a, C.christoffel x a l j * T x i a

/-- Covariant derivative of a `(2, 0)` component field:
`∇_l T^{ij} = ∂_l T^{ij} + Γ^i_{la} T^{aj} + Γ^j_{la} T^{ia}`. -/
noncomputable def covDeriv2Up (C : CoordinateMetric d)
    (T : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (l i j : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ l (fun y => T y i j) x
    + ∑ a, C.christoffel x i l a * T x a j
    + ∑ a, C.christoffel x j l a * T x i a

/-- Covariant derivative of the mixed-index Riemann curvature tensor:
`∇_l R^ρ_{σμν} = ∂_l R^ρ_{σμν} + Γ^ρ_{la} R^a_{σμν} - Γ^a_{lσ} R^ρ_{aμν}
  - Γ^a_{lμ} R^ρ_{σaν} - Γ^a_{lν} R^ρ_{σμa}`. -/
noncomputable def covDerivRiemann (C : CoordinateMetric d)
    (x : SpaceTime d) (l ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ l (fun y => C.riemannComp y ρ σ μ ν) x
    + ∑ a, C.christoffel x ρ l a * C.riemannComp x a σ μ ν
    - ∑ a, C.christoffel x a l σ * C.riemannComp x ρ a μ ν
    - ∑ a, C.christoffel x a l μ * C.riemannComp x ρ σ a ν
    - ∑ a, C.christoffel x a l ν * C.riemannComp x ρ σ μ a

/-- Covariant divergence of a `(0, 2)` component field:
`(∇·T)_j = g^{μν} ∇_μ T_{νj}`. -/
noncomputable def covDiv2 (C : CoordinateMetric d)
    (T : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (j : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ μ, ∑ ν, C.ginvComp x μ ν * covDeriv2 C T x μ ν j

/-- Component formula for `covDeriv2`. -/
lemma covDeriv2_eq (C : CoordinateMetric d)
    (T : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (l i j : Fin 1 ⊕ Fin d) :
    covDeriv2 C T x l i j =
      ∂_ l (fun y => T y i j) x
        - ∑ a, C.christoffel x a l i * T x a j
        - ∑ a, C.christoffel x a l j * T x i a := rfl

/-- Component formula for `covDeriv2Up`. -/
lemma covDeriv2Up_eq (C : CoordinateMetric d)
    (T : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (l i j : Fin 1 ⊕ Fin d) :
    covDeriv2Up C T x l i j =
      ∂_ l (fun y => T y i j) x
        + ∑ a, C.christoffel x i l a * T x a j
        + ∑ a, C.christoffel x j l a * T x i a := rfl

/-- Component formula for `covDerivRiemann`. -/
lemma covDerivRiemann_eq (C : CoordinateMetric d)
    (x : SpaceTime d) (l ρ σ μ ν : Fin 1 ⊕ Fin d) :
    covDerivRiemann C x l ρ σ μ ν =
      ∂_ l (fun y => C.riemannComp y ρ σ μ ν) x
        + ∑ a, C.christoffel x ρ l a * C.riemannComp x a σ μ ν
        - ∑ a, C.christoffel x a l σ * C.riemannComp x ρ a μ ν
        - ∑ a, C.christoffel x a l μ * C.riemannComp x ρ σ a ν
        - ∑ a, C.christoffel x a l ν * C.riemannComp x ρ σ μ a := rfl

/-- Component formula for `covDiv2`. -/
lemma covDiv2_eq (C : CoordinateMetric d)
    (T : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (x : SpaceTime d) (j : Fin 1 ⊕ Fin d) :
    covDiv2 C T x j = ∑ μ, ∑ ν, C.ginvComp x μ ν * covDeriv2 C T x μ ν j := rfl

/-- Differentiability of the coordinate Riemann components from `C²` Christoffel symbols. -/
lemma differentiableAt_riemannComp (C : CoordinateMetric d) {x : SpaceTime d}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    DifferentiableAt ℝ (fun y => C.riemannComp y ρ σ μ ν) x := by
  have hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x :=
    fun k i j => (hΓC2 k i j).differentiableAt two_ne_zero
  have hdΓD : ∀ a k i j,
      DifferentiableAt ℝ (fun y => ∂_ a (fun z => C.christoffel z k i j) y) x :=
    fun a k i j => SpaceTime.deriv_differentiableAt a (hΓC2 k i j)
  simp only [CoordinateMetric.riemannComp]
  refine ((hdΓD μ ρ ν σ).sub (hdΓD ν ρ μ σ)).add ?_
  refine DifferentiableAt.fun_sum fun l _ => ?_
  exact ((hΓD ρ μ l).mul (hΓD l ν σ)).sub ((hΓD ρ ν l).mul (hΓD l μ σ))

/-!

## B. Algebraic core of the second Bianchi identity

The algebraic core isolates the index bookkeeping: with Christoffel symbols symmetric in their
lower indices and commuting second partial derivatives of the Christoffel symbols, the cyclic sum
of the covariant derivative of the Riemann tensor vanishes.

-/

/-- Algebraic core of the second Bianchi identity in arbitrary dimension, parameterised by
`(Γ, dΓ, ddΓ)` with `Γ^k_{ij} = Γ^k_{ji}` and `ddΓ_{ab} = ddΓ_{ba}`. -/
lemma second_bianchi_of {ι : Type*} [Fintype ι]
    (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ)
    (ddΓ : ι → ι → ι → ι → ι → ℝ)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hdd : ∀ a b k i j, ddΓ a b k i j = ddΓ b a k i j)
    (l ρ σ μ ν : ι) :
    let R : ι → ι → ι → ι → ℝ := fun r s m p =>
      dΓ m r p s - dΓ p r m s + ∑ c, (Γ r m c * Γ c p s - Γ r p c * Γ c m s)
    let dR : ι → ι → ι → ι → ι → ℝ := fun a r s m p =>
      ddΓ a m r p s - ddΓ a p r m s
        + ∑ c, (dΓ a r m c * Γ c p s + Γ r m c * dΓ a c p s
              - dΓ a r p c * Γ c m s - Γ r p c * dΓ a c m s)
    let covR : ι → ι → ι → ι → ι → ℝ := fun a r s m p =>
      dR a r s m p
        + ∑ k, Γ r a k * R k s m p
        - ∑ k, Γ k a s * R r k m p
        - ∑ k, Γ k a m * R r s k p
        - ∑ k, Γ k a p * R r s m k
    covR l ρ σ μ ν + covR μ ρ σ ν l + covR ν ρ σ l μ = 0 := by
  intro R dR covR
  have hRskew : ∀ r s m p, R r s m p = -R r s p m := by
    intro r s m p
    simp only [R]
    have hs : (∑ c, (Γ r m c * Γ c p s - Γ r p c * Γ c m s)) =
        -(∑ c, (Γ r p c * Γ c m s - Γ r m c * Γ c p s)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [hs]
    ring
  have htors :
      (-(∑ k, Γ k l μ * R ρ σ k ν) - ∑ k, Γ k l ν * R ρ σ μ k) +
      (-(∑ k, Γ k μ ν * R ρ σ k l) - ∑ k, Γ k μ l * R ρ σ ν k) +
      (-(∑ k, Γ k ν l * R ρ σ k μ) - ∑ k, Γ k ν μ * R ρ σ l k) = 0 := by
    have h1 : ∀ a b c : ι,
        ∑ k, Γ k b a * R ρ σ c k = -(∑ k, Γ k a b * R ρ σ k c) := by
      intro a b c
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hΓ k b a, hRskew ρ σ c k]
      ring
    rw [h1 l μ ν, h1 μ ν l, h1 ν l μ]
    ring
  have hdd_sum :
      (ddΓ l μ ρ ν σ - ddΓ l ν ρ μ σ) +
      (ddΓ μ ν ρ l σ - ddΓ μ l ρ ν σ) +
      (ddΓ ν l ρ μ σ - ddΓ ν μ ρ l σ) = 0 := by
    rw [hdd μ l ρ ν σ, hdd ν μ ρ l σ, hdd l ν ρ μ σ]
    ring
  have hcubic_pair : ∀ a b c : ι,
      (∑ k, Γ ρ a k * ∑ m, Γ k b m * Γ m c σ) =
      (∑ k, Γ k c σ * ∑ m, Γ ρ a m * Γ m b k) := by
    intro a b c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp only [covR]
  have hcore :
      (dR l ρ σ μ ν + ∑ k, Γ ρ l k * R k σ μ ν - ∑ k, Γ k l σ * R ρ k μ ν) +
      (dR μ ρ σ ν l + ∑ k, Γ ρ μ k * R k σ ν l - ∑ k, Γ k μ σ * R ρ k ν l) +
      (dR ν ρ σ l μ + ∑ k, Γ ρ ν k * R k σ l μ - ∑ k, Γ k ν σ * R ρ k l μ) = 0 := by
    simp only [dR, R, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hcubic_pair l μ ν, hcubic_pair l ν μ,
        hcubic_pair μ ν l, hcubic_pair μ l ν,
        hcubic_pair ν l μ, hcubic_pair ν μ l]
    have hlin :
        ((∑ c, dΓ l ρ μ c * Γ c ν σ) + (∑ c, Γ ρ μ c * dΓ l c ν σ)
          - (∑ c, dΓ l ρ ν c * Γ c μ σ) - (∑ c, Γ ρ ν c * dΓ l c μ σ)
          + (∑ k, Γ ρ l k * dΓ μ k ν σ) - (∑ k, Γ ρ l k * dΓ ν k μ σ)
          - (∑ k, Γ k l σ * dΓ μ ρ ν k) + (∑ k, Γ k l σ * dΓ ν ρ μ k)) +
        ((∑ c, dΓ μ ρ ν c * Γ c l σ) + (∑ c, Γ ρ ν c * dΓ μ c l σ)
          - (∑ c, dΓ μ ρ l c * Γ c ν σ) - (∑ c, Γ ρ l c * dΓ μ c ν σ)
          + (∑ k, Γ ρ μ k * dΓ ν k l σ) - (∑ k, Γ ρ μ k * dΓ l k ν σ)
          - (∑ k, Γ k μ σ * dΓ ν ρ l k) + (∑ k, Γ k μ σ * dΓ l ρ ν k)) +
        ((∑ c, dΓ ν ρ l c * Γ c μ σ) + (∑ c, Γ ρ l c * dΓ ν c μ σ)
          - (∑ c, dΓ ν ρ μ c * Γ c l σ) - (∑ c, Γ ρ μ c * dΓ ν c l σ)
          + (∑ k, Γ ρ ν k * dΓ l k μ σ) - (∑ k, Γ ρ ν k * dΓ μ k l σ)
          - (∑ k, Γ k ν σ * dΓ l ρ μ k) + (∑ k, Γ k ν σ * dΓ μ ρ l k)) = 0 := by
      have hm : ∀ (f g : ι → ℝ), (∑ k, f k * g k) = ∑ k, g k * f k := by
        intro f g
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [hm (fun k => Γ k l σ), hm (fun k => Γ k μ σ), hm (fun k => Γ k ν σ)]
      ring
    linarith
  linarith

/-!

## C. The second Bianchi identity for a coordinate metric

The coordinate derivative of the Riemann components is expanded with the product rule, and then
instantiated in the algebraic core.

-/

/-- The coordinate derivative of the Riemann components, expanded in Christoffel symbols and
their derivatives. -/
lemma deriv_riemannComp_eq (C : CoordinateMetric d) {x : SpaceTime d}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (a r s m p : Fin 1 ⊕ Fin d) :
    ∂_ a (fun y => C.riemannComp y r s m p) x =
      ∂_ a (fun y => ∂_ m (fun z => C.christoffel z r p s) y) x
        - ∂_ a (fun y => ∂_ p (fun z => C.christoffel z r m s) y) x
        + ∑ c, (∂_ a (fun y => C.christoffel y r m c) x * C.christoffel x c p s
          + C.christoffel x r m c * ∂_ a (fun y => C.christoffel y c p s) x
          - ∂_ a (fun y => C.christoffel y r p c) x * C.christoffel x c m s
          - C.christoffel x r p c * ∂_ a (fun y => C.christoffel y c m s) x) := by
  have hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x :=
    fun k i j => (hΓC2 k i j).differentiableAt two_ne_zero
  have hdΓD : ∀ b k i j,
      DifferentiableAt ℝ (fun y => ∂_ b (fun z => C.christoffel z k i j) y) x :=
    fun b k i j => SpaceTime.deriv_differentiableAt b (hΓC2 k i j)
  have hA : DifferentiableAt ℝ (fun y =>
      ∂_ m (fun z => C.christoffel z r p s) y) x := hdΓD m r p s
  have hB : DifferentiableAt ℝ (fun y =>
      ∂_ p (fun z => C.christoffel z r m s) y) x := hdΓD p r m s
  have hS : DifferentiableAt ℝ (fun y =>
      ∑ c, (C.christoffel y r m c * C.christoffel y c p s
        - C.christoffel y r p c * C.christoffel y c m s)) x :=
    DifferentiableAt.fun_sum fun c _ =>
      ((hΓD r m c).mul (hΓD c p s)).sub ((hΓD r p c).mul (hΓD c m s))
  unfold CoordinateMetric.riemannComp
  rw [SpaceTime.deriv_add_at a
      (f := fun y => ∂_ m (fun z => C.christoffel z r p s) y
        - ∂_ p (fun z => C.christoffel z r m s) y)
      (g := fun y => ∑ c, (C.christoffel y r m c * C.christoffel y c p s
        - C.christoffel y r p c * C.christoffel y c m s)) (hA.sub hB) hS,
    SpaceTime.deriv_sub_at a hA hB]
  have hsum : ∂_ a (fun y => ∑ c, (C.christoffel y r m c * C.christoffel y c p s
      - C.christoffel y r p c * C.christoffel y c m s)) x =
      ∑ c, ∂_ a (fun y => (C.christoffel y r m c * C.christoffel y c p s
        - C.christoffel y r p c * C.christoffel y c m s)) x :=
    SpaceTime.deriv_sum_at a _ fun c =>
      ((hΓD r m c).mul (hΓD c p s)).sub ((hΓD r p c).mul (hΓD c m s))
  rw [hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [SpaceTime.deriv_sub_at a
      (f := fun y => C.christoffel y r m c * C.christoffel y c p s)
      (g := fun y => C.christoffel y r p c * C.christoffel y c m s)
      ((hΓD r m c).mul (hΓD c p s)) ((hΓD r p c).mul (hΓD c m s)),
    SpaceTime.deriv_mul_at a (f := fun y => C.christoffel y r m c)
      (g := fun y => C.christoffel y c p s) (hΓD r m c) (hΓD c p s),
    SpaceTime.deriv_mul_at a (f := fun y => C.christoffel y r p c)
      (g := fun y => C.christoffel y c m s) (hΓD r p c) (hΓD c m s)]
  ring

/-- **General second Bianchi identity** in arbitrary coordinates and dimension for a coordinate
metric: `∇_l R^ρ_{σμν} + ∇_μ R^ρ_{σνl} + ∇_ν R^ρ_{σlμ} = 0`. -/
lemma second_bianchi (C : CoordinateMetric d) {x : SpaceTime d}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => C.christoffel y k i j) x)
    (l ρ σ μ ν : Fin 1 ⊕ Fin d) :
    covDerivRiemann C x l ρ σ μ ν
      + covDerivRiemann C x μ ρ σ ν l
      + covDerivRiemann C x ν ρ σ l μ = 0 := by
  have hderiv := fun a r s m p => deriv_riemannComp_eq C hΓC2 a r s m p
  have halg := second_bianchi_of
    (ι := Fin 1 ⊕ Fin d)
    (fun k i j => C.christoffel x k i j)
    (fun a k i j => ∂_ a (fun y => C.christoffel y k i j) x)
    (fun a b k i j => ∂_ a (fun y => ∂_ b (fun z => C.christoffel z k i j) y) x)
    (fun k i j => C.christoffel_symm x k i j)
    (fun a b k i j => SpaceTime.deriv_comm_at a b (hΓC2 k i j))
    l ρ σ μ ν
  rw [covDerivRiemann, covDerivRiemann, covDerivRiemann]
  rw [hderiv, hderiv, hderiv]
  simpa only [CoordinateMetric.riemannComp] using halg

end Bianchi

end GeneralRelativity
