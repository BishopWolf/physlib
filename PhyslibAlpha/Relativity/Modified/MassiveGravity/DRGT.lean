/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.Basic
import Mathlib.Tactic.Ring

/-!

# Ghost-free dRGT massive gravity potentials

Elementary symmetric polynomials `e₀(K), …, e₃(K)` of the de Rham–Gabadadze–Tolley (dRGT)
building-block endomorphism `K^a_b = δ^a_b - (√(g⁻¹ f))^a_b` of `Lorentz.Vector 3` and the
ghost-free nonlinear potential on `DRGTTheory`.

## i. Overview

Nonlinear completion of massive gravity without reviving the Boulware–Deser ghost uses elementary
symmetric polynomials `e_k(K)` of `K`. This module represents `K` as a real linear endomorphism of
the Lorentz vector space `Lorentz.Vector 3`, defines the power traces in terms of its action on
the standard Lorentz basis, and evaluates the cubic dRGT potential
`DRGTTheory.potential T K = e₂(K) + T.α₃ e₃(K)`.

## ii. Key results

- `DRGTTheory` : cubic dRGT massive gravity model parameterized by coupling `α₃`.
- `traceK`, `traceKSq`, `traceKCube`, `elemSymm0`, `elemSymm1`, `elemSymm2`, `elemSymm3` : power
  traces and elementary symmetric polynomials of a Lorentz-vector endomorphism.
- `isotropicDeformation`, `elemSymm_isotropic3`, `DRGTTheory.potential`,
  `DRGTTheory.potential_vacuum_zero` : isotropic evaluation and vanishing Minkowski vacuum
  potential.

## iii. Table of contents

- A. dRGT elementary symmetric potential polynomials

## iv. References

* Claudia de Rham and Gregory Gabadadze, *Generalization of the Fierz-Pauli Action*, *Physical
  Review D* (2010), Sec. II-III (https://arxiv.org/pdf/1007.0443#page=3). [ref: deRhamGabadadze2010]
* Claudia de Rham, Gregory Gabadadze, and Andrew J. Tolley, *Resummation of Massive Gravity*,
  *Physical Review Letters* (2011), pp. 1-4 (https://arxiv.org/pdf/1011.1232#page=1).
  [ref: deRhamGabadadzeTolley2011]
* S. F. Hassan and Rachel A. Rosen, *Resolving the Ghost Problem in Nonlinear Massive Gravity*,
  *Physical Review Letters* 108, 041101 (2012) (https://arxiv.org/pdf/1106.3344#page=1).
  [ref: HassanRosen2012]
* Kurt Hinterbichler, *Theoretical Aspects of Massive Gravity*, *Reviews of Modern Physics* 84, pp.
  671-710 (2012), Sec. V (https://arxiv.org/pdf/1105.3735#page=18). [ref: Hinterbichler2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace MassiveGravity

open Lorentz

/-!

## A. dRGT elementary symmetric potential polynomials

Expressing the nonlinear graviton mass potential in terms of the elementary symmetric polynomials
built from the power traces of the Lorentz-vector endomorphism `K` guarantees the absence of the
sixth Boulware–Deser ghost degree of freedom.

-/

/-- Endomorphisms of the four-dimensional real Lorentz vector space; the dRGT building block
`K^a_b` acts on `Lorentz.Vector 3`. -/
abbrev LorentzEndomorphism := Lorentz.Vector 3 →ₗ[ℝ] Lorentz.Vector 3

/-- Component `K^a_b` of a Lorentz-vector endomorphism in the standard Lorentz basis. -/
noncomputable def endComp (K : LorentzEndomorphism) (a b : Fin 1 ⊕ Fin 3) : ℝ :=
  K (Lorentz.Vector.basis b) a

/-- Cubic de Rham–Gabadadze–Tolley (dRGT) massive gravity theory parameterized by `α₃`. -/
structure DRGTTheory where
  /-- Dimensionless coupling `α₃` of the cubic elementary symmetric polynomial `e₃(K)`. -/
  α3 : ℝ

/-- Linear trace `tr(K)` of the dRGT building-block endomorphism. -/
noncomputable def traceK (K : LorentzEndomorphism) : ℝ :=
  ∑ a : Fin 1 ⊕ Fin 3, endComp K a a

/-- Quadratic power trace `tr(K²)`. -/
noncomputable def traceKSq (K : LorentzEndomorphism) : ℝ :=
  ∑ a : Fin 1 ⊕ Fin 3, K (K (Lorentz.Vector.basis a)) a

/-- Cubic power trace `tr(K³)`. -/
noncomputable def traceKCube (K : LorentzEndomorphism) : ℝ :=
  ∑ a : Fin 1 ⊕ Fin 3, K (K (K (Lorentz.Vector.basis a))) a

/-- Zeroth dRGT elementary symmetric polynomial `e₀(K) = 1`. -/
def elemSymm0 (_K : LorentzEndomorphism) : ℝ := 1

/-- First dRGT elementary symmetric polynomial `e₁(K) = [K] = tr(K)`. -/
noncomputable def elemSymm1 (K : LorentzEndomorphism) : ℝ := traceK K

/-- Second dRGT elementary symmetric polynomial `e₂(K) = ½ ([K]² - [K²])`. -/
noncomputable def elemSymm2 (K : LorentzEndomorphism) : ℝ :=
  (1 / 2) * (traceK K ^ 2 - traceKSq K)

/-- Third dRGT elementary symmetric polynomial `e₃(K) = ⅙ ([K]³ - 3 [K] [K²] + 2 [K³])`. -/
noncomputable def elemSymm3 (K : LorentzEndomorphism) : ℝ :=
  (1 / 6) * (traceK K ^ 3 - 3 * traceK K * traceKSq K + 2 * traceKCube K)

/-- Isotropic spatial deformation `K`: it annihilates the time basis vector and acts as `λ` on the
three spatial basis vectors. -/
noncomputable def isotropicDeformation (lam : ℝ) : LorentzEndomorphism where
  toFun v := ⟨fun μ => if μ = Sum.inl 0 then 0 else lam * v μ⟩
  map_add' v w := by
    ext μ
    by_cases h : μ = Sum.inl 0 <;> simp [h]; ring
  map_smul' c v := by
    ext μ
    by_cases h : μ = Sum.inl 0 <;> simp [h]; ring

/-- On an isotropic spatial deformation `K = diag(0, λ, λ, λ)`, the elementary symmetric
polynomials evaluate to the binomial values `e₁ = 3 λ`, `e₂ = 3 λ²`, `e₃ = λ³`. -/
lemma elemSymm_isotropic3 (lam : ℝ) :
    elemSymm1 (isotropicDeformation lam) = 3 * lam ∧
      elemSymm2 (isotropicDeformation lam) = 3 * lam ^ 2 ∧
      elemSymm3 (isotropicDeformation lam) = lam ^ 3 := by
  have hdiag : ∀ a : Fin 1 ⊕ Fin 3,
      (isotropicDeformation lam (Lorentz.Vector.basis a)) a =
        if a = Sum.inl 0 then 0 else lam := by
    intro a
    simp [isotropicDeformation]
  have hsum : ∀ (f : Fin 1 ⊕ Fin 3 → ℝ),
      (∑ a : Fin 1 ⊕ Fin 3, f a) =
        f (Sum.inl 0) + (f (Sum.inr 0) + (f (Sum.inr 1) + f (Sum.inr 2))) := by
    intro f
    rw [Fintype.sum_sum_type]
    simp [Fin.sum_univ_three]
    ring
  have hK : ∀ a : Fin 1 ⊕ Fin 3,
      isotropicDeformation lam (Lorentz.Vector.basis a) a =
        if a = Sum.inl 0 then 0 else lam := hdiag
  have hK2 : ∀ a : Fin 1 ⊕ Fin 3,
      isotropicDeformation lam
          (isotropicDeformation lam (Lorentz.Vector.basis a)) a =
        if a = Sum.inl 0 then 0 else lam ^ 2 := by
    intro a
    rcases a with i | i
    · fin_cases i; simp [isotropicDeformation]
    · simp [isotropicDeformation]
      ring
  have hK3 : ∀ a : Fin 1 ⊕ Fin 3,
      isotropicDeformation lam (isotropicDeformation lam
          (isotropicDeformation lam (Lorentz.Vector.basis a))) a =
        if a = Sum.inl 0 then 0 else lam ^ 3 := by
    intro a
    rcases a with i | i
    · fin_cases i; simp [isotropicDeformation]
    · simp [isotropicDeformation]
      ring
  have h1 : traceK (isotropicDeformation lam) = 3 * lam := by
    simp only [traceK, endComp, hK, hsum]
    norm_num
    ring
  have h2 : traceKSq (isotropicDeformation lam) = 3 * lam ^ 2 := by
    simp only [traceKSq, hK2, hsum]
    norm_num
    ring
  have h3 : traceKCube (isotropicDeformation lam) = 3 * lam ^ 3 := by
    simp only [traceKCube, hK3, hsum]
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [elemSymm1] using h1
  · simp [elemSymm2, h1, h2]
    ring
  · simp [elemSymm3, h1, h2, h3]
    ring

/-- Cubic dRGT ghost-free potential `U(K) = e₂(K) + T.α₃ e₃(K)` for a `DRGTTheory`
(normalized so the quadratic term reproduces the Fierz–Pauli mass term). -/
noncomputable def DRGTTheory.potential (T : DRGTTheory) (K : LorentzEndomorphism) : ℝ :=
  elemSymm2 K + T.α3 * elemSymm3 K

/-- At the Minkowski vacuum `K = 0` (`g = f`), the dRGT potential of any `DRGTTheory` vanishes
identically (zero cosmological constant / tadpole-free vacuum). -/
lemma DRGTTheory.potential_vacuum_zero (T : DRGTTheory) :
    T.potential 0 = 0 := by
  simp [DRGTTheory.potential, elemSymm2, elemSymm3, traceK, traceKSq, traceKCube, endComp]

end MassiveGravity

end Modified

end GeneralRelativity
