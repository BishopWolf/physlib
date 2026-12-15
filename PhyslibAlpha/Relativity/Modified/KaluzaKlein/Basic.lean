/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# Five-dimensional Kaluza–Klein metric ansatz

Five-dimensional Kaluza–Klein metric `G_{AB}`, explicit analytical inverse `G^{AB}`, using the
upstream four-dimensional spacetime `SpaceTime 3`, a `CoordinateMetric 3`, a Lorentz-vector
electromagnetic potential, and a dilaton scalar.

## i. Overview

Kaluza–Klein theory combines a four-dimensional metric `g_{μν}`, an electromagnetic four-potential
`A_μ`, and a dilaton scalar `φ` into the five-dimensional metric
`G_{μν} = g_{μν} + φ² A_μ A_ν`, `G_{μ4} = φ² A_μ`, `G_{44} = φ²`. Here the four-dimensional base
lives on `SpaceTime 3` with a `CoordinateMetric 3`, `A` is a `Lorentz.Vector 3`, and the fifth
Lorentz index is the last spatial component of the five-dimensional `SpaceTime 4` index set
`Fin 1 ⊕ Fin 4`. This module defines `KaluzaKleinData`, the five-dimensional metric
`kkMetricTensor`, and the explicit analytical inverse `kkMetricInv`.

## ii. Key results

- `KaluzaKleinData` : five-dimensional Kaluza–Klein configuration `(M, x, A, φ)`.
- `baseIndex`, `extendedPotential`, `kkMetricComp`, `kkMetricTensor`,
  `kkMetricTensor_basis_repr_apply` : five-dimensional metric components built from
  `CoordinateMetric.gComp x` and the Lorentz vector `A`.
- `contravariantPotential`, `kkMetricInvComp`, `kkMetricInv`,
  `kkMetricInv_basis_repr_apply` : analytical inverse components built from
  `CoordinateMetric.ginvComp x`.
- `kkMetricInvTensor_symm` : symmetry of the inverse metric tensor on the regular base domain.
- `kkMetricPullbackTensor` : pullback `J^ρ_μ J^σ_ν G_{ρσ}` of a covariant tensor by a mixed tensor.
- `kkMetricTensor_contract_inv`, `kkMetricInv_contract_tensor` : certified mutual-inverse tensor
  contractions on the regular base domain.

## iii. Table of contents

- A. Five-dimensional Kaluza–Klein metric and inverse

## iv. References

* Theodor Kaluza, *Zum Unitätsproblem der Physik*, *Sitzungsberichte der Preußischen Akademie der
  Wissenschaften zu Berlin, Mathematisch-Physikalische Klasse* (1921), pp. 966-972.
  [ref: Kaluza1921]
* Oskar Klein, *Quantentheorie und fünfdimensionale Relativitätstheorie*, *Zeitschrift für Physik*
  37, pp. 895-906 (1926), Sec. 1-2. [ref: Klein1926]
* Oskar Klein, *The Atomicity of Electricity as a Quantum Theory Law*, *Nature* 118, p. 516 (1926).
  [ref: Klein1926Nature]
* J. M. Overduin and P. S. Wesson, *Kaluza-Klein Gravity*, *Physics Reports* 283, pp. 303-380
  (1997), Sec. 2 (https://arxiv.org/pdf/gr-qc/9805018#page=6). [ref: OverduinWesson1997]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace KaluzaKlein

open CoordinateMetric TensorSpecies Tensor
open scoped realLorentzTensor

/-!

## A. Five-dimensional Kaluza–Klein metric and inverse

Combining a 4D `CoordinateMetric 3`, a Lorentz-vector potential `A`, and a dilaton `φ` yields a
nondegenerate five-dimensional metric tensor together with its explicit block inverse.
-/

/-- Five-dimensional Kaluza–Klein configuration pairing a base 4D `CoordinateMetric 3` at
`x : SpaceTime 3`, a Lorentz-vector electromagnetic potential `A`, and a dilaton scalar `φ`. -/
structure KaluzaKleinData where
  /-- Base four-dimensional spacetime metric. -/
  M : CoordinateMetric 3
  /-- Base spacetime point at which component formulas are evaluated. -/
  x : SpaceTime 3
  /-- Electromagnetic four-potential as a Lorentz vector. -/
  A : Lorentz.Vector 3
  /-- Scalar dilaton field `φ`. -/
  φ : ℝ

/-- Decompose a five-dimensional index `Fin 1 ⊕ Fin 4` into a four-dimensional base index
`Fin 1 ⊕ Fin 3` or the compact fifth direction (`none`). -/
def baseIndex (μ : Fin 1 ⊕ Fin 4) : Option (Fin 1 ⊕ Fin 3) :=
  match μ with
  | Sum.inl i => some (Sum.inl i)
  | Sum.inr j =>
      if h : j.val < 3 then some (Sum.inr ⟨j.val, h⟩) else none

/-- The compact fifth-direction embedding of a base index `Fin 1 ⊕ Fin 3`. -/
def embedBase (a : Fin 1 ⊕ Fin 3) : Fin 1 ⊕ Fin 4 :=
  match a with
  | Sum.inl i => Sum.inl i
  | Sum.inr j => Sum.inr j.castSucc

/-- The compact fifth-direction index in `Fin 1 ⊕ Fin 4`. -/
def circleIndex : Fin 1 ⊕ Fin 4 := Sum.inr ⟨3, by decide⟩

/-- Embedding a base index into a five-dimensional index is inverted by `baseIndex`. -/
@[simp] lemma baseIndex_embedBase (a : Fin 1 ⊕ Fin 3) :
    baseIndex (embedBase a) = some a := by
  rcases a with i | j <;> simp [baseIndex, embedBase]

/-- The compact fifth-direction index has no base component. -/
@[simp] lemma baseIndex_circleIndex : baseIndex circleIndex = none := by
  simp [baseIndex, circleIndex]

/-- Five-component extension `(A_μ, 1)` of the Lorentz-vector potential. -/
def extendedPotential (A : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 4) : ℝ :=
  match baseIndex μ with
  | some a => A a
  | none => 1

/-- Covariant components of the five-dimensional Kaluza–Klein metric
`G_{AB} = g^{(4)}_{AB} + φ² A_A A_B` with `A_4 = 1`. -/
noncomputable def kkMetricComp (D : KaluzaKleinData) (μ ν : Fin 1 ⊕ Fin 4) : ℝ :=
  match baseIndex μ, baseIndex ν with
  | some a, some b => D.M.gComp D.x a b + D.φ ^ 2 * D.A a * D.A b
  | some a, none => D.φ ^ 2 * D.A a
  | none, some b => D.φ ^ 2 * D.A b
  | none, none => D.φ ^ 2

/-- The five-dimensional Kaluza–Klein metric as a covariant real Lorentz tensor on
`SpaceTime 4`. -/
noncomputable def kkMetricTensor (D : KaluzaKleinData) : ℝT[4, .down, .down] :=
  covTensorOfComp (kkMetricComp D)

/-- Standard-basis components of `kkMetricTensor` are `kkMetricComp`. -/
@[simp] lemma kkMetricTensor_basis_repr_apply (D : KaluzaKleinData)
    (b : ComponentIdx (S := realLorentzTensor 4) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr
        (kkMetricTensor D) b =
      kkMetricComp D (b 0) (b 1) := by
  simp [kkMetricTensor]

/-- The five-dimensional metric is symmetric whenever the base metric is symmetric. -/
lemma kkMetricTensor_symm (D : KaluzaKleinData) :
    {kkMetricTensor D | μ ν = kkMetricTensor D | ν μ}ᵀ := by
  apply covTensorOfComp_symm (kkMetricComp D)
  intro μ ν
  unfold kkMetricComp
  rcases hμ : baseIndex μ with _ | a <;> rcases hν : baseIndex ν with _ | b
  · rfl
  · simp
  · simp
  · simp only [D.M.gComp_symm D.x b a]
    ring

/-- Pullback `J^ρ_μ J^σ_ν G_{ρσ}` of a covariant `(0, 2)` real Lorentz tensor by a mixed
`(1, 1)` real Lorentz tensor on `SpaceTime 4`. -/
noncomputable def kkMetricPullbackTensor (J : ℝT[4, .up, .down])
    (G : ℝT[4, .down, .down]) : ℝT[4, .down, .down] :=
  covTensorOfComp fun μ ν =>
    ∑ ρ : Fin 1 ⊕ Fin 4, ∑ σ : Fin 1 ⊕ Fin 4,
      (Tensor.basis (S := realLorentzTensor 4) ![.up, .down]).repr J ![ρ, μ] *
        (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr G ![ρ, σ] *
          (Tensor.basis (S := realLorentzTensor 4) ![.up, .down]).repr J ![σ, ν]

/-- Standard-basis components of `kkMetricPullbackTensor` expand the tensor pullback. -/
@[simp] lemma kkMetricPullbackTensor_basis_repr_apply
    (J : ℝT[4, .up, .down]) (G : ℝT[4, .down, .down])
    (b : ComponentIdx (S := realLorentzTensor 4) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr
        (kkMetricPullbackTensor J G) b =
      ∑ ρ : Fin 1 ⊕ Fin 4, ∑ σ : Fin 1 ⊕ Fin 4,
        (Tensor.basis (S := realLorentzTensor 4) ![.up, .down]).repr J ![ρ, b 0] *
          (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr G ![ρ, σ] *
            (Tensor.basis (S := realLorentzTensor 4) ![.up, .down]).repr J ![σ, b 1] := by
  simp [kkMetricPullbackTensor]

/-- Contravariant four-potential `A^μ = ∑_ν g^{μν} A_ν`. -/
noncomputable def contravariantPotential (D : KaluzaKleinData)
    (a : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ k : Fin 1 ⊕ Fin 3, D.M.ginvComp D.x a k * D.A k

/-- Contravariant components of the analytical inverse five-dimensional Kaluza–Klein metric. -/
noncomputable def kkMetricInvComp (D : KaluzaKleinData) (μ ν : Fin 1 ⊕ Fin 4) : ℝ :=
  match baseIndex μ, baseIndex ν with
  | some a, some b => D.M.ginvComp D.x a b
  | some a, none => -contravariantPotential D a
  | none, some b => -contravariantPotential D b
  | none, none =>
      1 / D.φ ^ 2 + ∑ k : Fin 1 ⊕ Fin 3, D.A k * contravariantPotential D k

/-- The analytical inverse five-dimensional Kaluza–Klein metric as a contravariant real Lorentz
tensor on `SpaceTime 4`. -/
noncomputable def kkMetricInv (D : KaluzaKleinData) : ℝT[4, .up, .up] :=
  contraTensorOfComp (kkMetricInvComp D)

/-- Standard-basis components of `kkMetricInv` are `kkMetricInvComp`. -/
@[simp] lemma kkMetricInv_basis_repr_apply (D : KaluzaKleinData)
    (b : ComponentIdx (S := realLorentzTensor 4) ![.up, .up]) :
    (Tensor.basis (S := realLorentzTensor 4) ![.up, .up]).repr (kkMetricInv D) b =
      kkMetricInvComp D (b 0) (b 1) := by
  simp [kkMetricInv]

/-- The base-base block of the five-dimensional metric is `g_{ab} + φ² A_a A_b`. -/
@[simp] lemma kkMetricComp_base_base (D : KaluzaKleinData) (a b : Fin 1 ⊕ Fin 3) :
    kkMetricComp D (embedBase a) (embedBase b) =
      D.M.gComp D.x a b + D.φ ^ 2 * D.A a * D.A b := by
  simp [kkMetricComp, baseIndex_embedBase]

/-- The fifth-direction component `G_{44}` is `φ²`. -/
@[simp] lemma kkMetricComp_circle_circle (D : KaluzaKleinData) :
    kkMetricComp D circleIndex circleIndex = D.φ ^ 2 := by
  simp [kkMetricComp, baseIndex_circleIndex]

/-- The base-circle component `G_{a4}` is `φ² A_a`. -/
@[simp] lemma kkMetricComp_base_circle (D : KaluzaKleinData) (a : Fin 1 ⊕ Fin 3) :
    kkMetricComp D (embedBase a) circleIndex = D.φ ^ 2 * D.A a := by
  simp [kkMetricComp, baseIndex_embedBase, baseIndex_circleIndex]

/-- The circle-base component `G_{4a}` is `φ² A_a`. -/
@[simp] lemma kkMetricComp_circle_base (D : KaluzaKleinData) (a : Fin 1 ⊕ Fin 3) :
    kkMetricComp D circleIndex (embedBase a) = D.φ ^ 2 * D.A a := by
  simp [kkMetricComp, baseIndex_embedBase, baseIndex_circleIndex]

/-- The compact fifth-direction index differs from every embedded base index. -/
@[simp] lemma circleIndex_ne_embedBase (a : Fin 1 ⊕ Fin 3) : circleIndex ≠ embedBase a := by
  intro h
  have h' := congrArg baseIndex h
  simp at h'

@[simp] lemma embedBase_ne_circleIndex (a : Fin 1 ⊕ Fin 3) : embedBase a ≠ circleIndex :=
  fun h => circleIndex_ne_embedBase a h.symm

/-- Embedding a base index is injective. -/
@[simp] lemma embedBase_inj {a b : Fin 1 ⊕ Fin 3} : embedBase a = embedBase b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg baseIndex h
    simpa using h'
  · intro h
    subst h
    rfl

/-- A five-dimensional index whose base part is `some a` is the embedding of `a`. -/
lemma eq_embedBase_of_baseIndex_eq_some {μ : Fin 1 ⊕ Fin 4} {a : Fin 1 ⊕ Fin 3}
    (h : baseIndex μ = some a) : μ = embedBase a := by
  rcases μ with i | j
  · have hi : a = Sum.inl i := by simpa [baseIndex] using h.symm
    subst hi
    rfl
  · fin_cases j
    · have ha : a = Sum.inr 0 := by simpa [baseIndex] using h.symm
      subst ha
      rfl
    · have ha : a = Sum.inr 1 := by simpa [baseIndex] using h.symm
      subst ha
      rfl
    · have ha : a = Sum.inr 2 := by simpa [baseIndex] using h.symm
      subst ha
      rfl
    · simp [baseIndex] at h

/-- A five-dimensional index without a base part is the compact circle index. -/
lemma eq_circleIndex_of_baseIndex_eq_none {μ : Fin 1 ⊕ Fin 4}
    (h : baseIndex μ = none) : μ = circleIndex := by
  rcases μ with i | j
  · simp [baseIndex] at h
  · fin_cases j <;> simp_all [baseIndex, circleIndex]

/-- Symmetry of the five-dimensional Kaluza–Klein metric components. -/
lemma kkMetricComp_symm (D : KaluzaKleinData) (μ ν : Fin 1 ⊕ Fin 4) :
    kkMetricComp D μ ν = kkMetricComp D ν μ := by
  unfold kkMetricComp
  rcases hμ : baseIndex μ with _ | a <;> rcases hν : baseIndex ν with _ | b
  · simp
  · simp
  · simp
  · simp [D.M.gComp_symm D.x b a]
    ring

/-- The base-base block of the five-dimensional inverse metric is `g^{ab}`. -/
@[simp] lemma kkMetricInvComp_base_base (D : KaluzaKleinData) (a b : Fin 1 ⊕ Fin 3) :
    kkMetricInvComp D (embedBase a) (embedBase b) = D.M.ginvComp D.x a b := by
  simp [kkMetricInvComp, baseIndex_embedBase]

/-- The base-circle block of the five-dimensional inverse metric is `-A^a`. -/
@[simp] lemma kkMetricInvComp_base_circle (D : KaluzaKleinData) (a : Fin 1 ⊕ Fin 3) :
    kkMetricInvComp D (embedBase a) circleIndex = -contravariantPotential D a := by
  simp [kkMetricInvComp, baseIndex_embedBase, baseIndex_circleIndex]

/-- The circle-base block of the five-dimensional inverse metric is `-A^a`. -/
@[simp] lemma kkMetricInvComp_circle_base (D : KaluzaKleinData) (a : Fin 1 ⊕ Fin 3) :
    kkMetricInvComp D circleIndex (embedBase a) = -contravariantPotential D a := by
  simp [kkMetricInvComp, baseIndex_embedBase, baseIndex_circleIndex]

/-- The fifth-direction component `G^{44}` of the inverse metric. -/
@[simp] lemma kkMetricInvComp_circle_circle (D : KaluzaKleinData) :
    kkMetricInvComp D circleIndex circleIndex =
      1 / D.φ ^ 2 + ∑ k : Fin 1 ⊕ Fin 3, D.A k * contravariantPotential D k := by
  simp [kkMetricInvComp, baseIndex_circleIndex]

/-- Splitting a sum over `Fin 1 ⊕ Fin 4` into the embedded base indices and the circle index. -/
lemma sum_fin_one_add_four (f : Fin 1 ⊕ Fin 4 → ℝ) :
    (∑ ρ : Fin 1 ⊕ Fin 4, f ρ) =
      (∑ a : Fin 1 ⊕ Fin 3, f (embedBase a)) + f circleIndex := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_four,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp [embedBase, circleIndex]
  ring

/-- Symmetry of the five-dimensional inverse metric components on the regular base domain. -/
lemma kkMetricInvComp_symm (D : KaluzaKleinData) (hx : D.x ∈ D.M.domain)
    (μ ν : Fin 1 ⊕ Fin 4) : kkMetricInvComp D μ ν = kkMetricInvComp D ν μ := by
  unfold kkMetricInvComp
  rcases hμ : baseIndex μ with _ | a <;> rcases hν : baseIndex ν with _ | b
  · simp
  · simp
  · simp
  · simp [D.M.ginvComp_symm hx b a]

/-- Symmetry of the inverse five-dimensional metric tensor on the regular base domain. -/
lemma kkMetricInvTensor_symm (D : KaluzaKleinData) (hx : D.x ∈ D.M.domain) :
    {kkMetricInv D | μ ν = kkMetricInv D | ν μ}ᵀ := by
  apply (Tensor.basis (S := realLorentzTensor 4) ![.up, .up]).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    kkMetricInv_basis_repr_apply]
  exact kkMetricInvComp_symm D hx (b 0) (b 1)

/-- Contracting the contravariant potential with the base metric recovers the potential. -/
private lemma contravariantPotential_mul_g (D : KaluzaKleinData) (hx : D.x ∈ D.M.domain)
    (b : Fin 1 ⊕ Fin 3) :
    (∑ c : Fin 1 ⊕ Fin 3, contravariantPotential D c * D.M.gComp D.x c b) = D.A b := by
  calc (∑ c : Fin 1 ⊕ Fin 3, contravariantPotential D c * D.M.gComp D.x c b)
      = ∑ k : Fin 1 ⊕ Fin 3, D.A k *
          (∑ c : Fin 1 ⊕ Fin 3,
            D.M.ginvComp D.x k c * D.M.gComp D.x c b) := by
        unfold contravariantPotential
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [D.M.ginvComp_symm hx c k]
        ring
    _ = D.A b := by
        rw [Finset.sum_eq_single b]
        · simp [D.M.sum_ginv_mul_g hx]
        · intro k _ hk
          rw [D.M.sum_ginv_mul_g hx k b]
          simp [hk]
        · intro hb
          exact absurd (Finset.mem_univ b) hb

/-- Base-base block of the left-inverse contraction `G^{aρ} G_{ρb} = δ^a_b`. -/
private lemma kkMetricInv_mul_kkMetric_base_base (D : KaluzaKleinData)
    (hx : D.x ∈ D.M.domain) (a b : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 4,
      kkMetricInvComp D (embedBase a) ρ * kkMetricComp D ρ (embedBase b)) =
      if a = b then 1 else 0 := by
  rw [sum_fin_one_add_four]
  have hterm : ∀ c : Fin 1 ⊕ Fin 3,
      kkMetricInvComp D (embedBase a) (embedBase c) *
        kkMetricComp D (embedBase c) (embedBase b) =
      D.M.ginvComp D.x a c * D.M.gComp D.x c b
        + D.φ ^ 2 * D.A b * (D.M.ginvComp D.x a c * D.A c) := by
    intro c
    simp only [kkMetricInvComp_base_base, kkMetricComp_base_base]
    ring
  have hcircle : kkMetricInvComp D (embedBase a) circleIndex *
      kkMetricComp D circleIndex (embedBase b) =
      -(D.φ ^ 2 * D.A b * contravariantPotential D a) := by
    simp only [kkMetricInvComp_base_circle, kkMetricComp_circle_base]
    ring
  rw [Finset.sum_congr rfl fun c _ => hterm c, hcircle, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  unfold contravariantPotential
  rw [D.M.sum_ginv_mul_g hx a b]
  ring

/-- Base-circle block of the left-inverse contraction `G^{aρ} G_{ρ4} = 0`. -/
private lemma kkMetricInv_mul_kkMetric_base_circle (D : KaluzaKleinData)
    (a : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 4,
      kkMetricInvComp D (embedBase a) ρ * kkMetricComp D ρ circleIndex) = 0 := by
  rw [sum_fin_one_add_four]
  have hterm : ∀ c : Fin 1 ⊕ Fin 3,
      kkMetricInvComp D (embedBase a) (embedBase c) *
        kkMetricComp D (embedBase c) circleIndex =
      D.φ ^ 2 * (D.M.ginvComp D.x a c * D.A c) := by
    intro c
    simp only [kkMetricInvComp_base_base, kkMetricComp_base_circle]
    ring
  have hcircle : kkMetricInvComp D (embedBase a) circleIndex *
      kkMetricComp D circleIndex circleIndex =
      -(D.φ ^ 2 * contravariantPotential D a) := by
    simp only [kkMetricInvComp_base_circle, kkMetricComp_circle_circle]
    ring
  rw [Finset.sum_congr rfl fun c _ => hterm c, hcircle, ← Finset.mul_sum]
  unfold contravariantPotential
  ring

/-- Circle-base block of the left-inverse contraction `G^{4ρ} G_{ρb} = 0`. -/
private lemma kkMetricInv_mul_kkMetric_circle_base (D : KaluzaKleinData)
    (hx : D.x ∈ D.M.domain) (hφ : D.φ ≠ 0) (b : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 4,
      kkMetricInvComp D circleIndex ρ * kkMetricComp D ρ (embedBase b)) = 0 := by
  rw [sum_fin_one_add_four]
  have hterm : ∀ c : Fin 1 ⊕ Fin 3,
      kkMetricInvComp D circleIndex (embedBase c) *
        kkMetricComp D (embedBase c) (embedBase b) =
      -(contravariantPotential D c * D.M.gComp D.x c b)
        - D.φ ^ 2 * D.A b * (contravariantPotential D c * D.A c) := by
    intro c
    simp only [kkMetricInvComp_circle_base, kkMetricComp_base_base]
    ring
  have hcircle : kkMetricInvComp D circleIndex circleIndex *
      kkMetricComp D circleIndex (embedBase b) =
      D.A b + D.φ ^ 2 * D.A b *
        (∑ k : Fin 1 ⊕ Fin 3, D.A k * contravariantPotential D k) := by
    simp only [kkMetricInvComp_circle_circle, kkMetricComp_circle_base]
    have hφ2 : D.φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ
    field_simp [hφ2]
  rw [Finset.sum_congr rfl fun c _ => hterm c, hcircle, Finset.sum_sub_distrib]
  have hsum : (∑ c : Fin 1 ⊕ Fin 3,
      -(contravariantPotential D c * D.M.gComp D.x c b)) = -D.A b := by
    rw [Finset.sum_neg_distrib, contravariantPotential_mul_g D hx b]
  have hsum2 : (∑ c : Fin 1 ⊕ Fin 3,
      D.φ ^ 2 * D.A b * (contravariantPotential D c * D.A c)) =
      D.φ ^ 2 * D.A b *
        (∑ k : Fin 1 ⊕ Fin 3, D.A k * contravariantPotential D k) := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hsum, hsum2]
  ring

/-- Circle-circle block of the left-inverse contraction `G^{4ρ} G_{ρ4} = 1`. -/
private lemma kkMetricInv_mul_kkMetric_circle_circle (D : KaluzaKleinData)
    (hφ : D.φ ≠ 0) :
    (∑ ρ : Fin 1 ⊕ Fin 4,
      kkMetricInvComp D circleIndex ρ * kkMetricComp D ρ circleIndex) = 1 := by
  rw [sum_fin_one_add_four]
  have hterm : ∀ c : Fin 1 ⊕ Fin 3,
      kkMetricInvComp D circleIndex (embedBase c) *
        kkMetricComp D (embedBase c) circleIndex =
      -(D.φ ^ 2 * (contravariantPotential D c * D.A c)) := by
    intro c
    simp only [kkMetricInvComp_circle_base, kkMetricComp_base_circle]
    ring
  have hcircle : kkMetricInvComp D circleIndex circleIndex *
      kkMetricComp D circleIndex circleIndex =
      1 + D.φ ^ 2 *
        (∑ k : Fin 1 ⊕ Fin 3, D.A k * contravariantPotential D k) := by
    simp only [kkMetricInvComp_circle_circle, kkMetricComp_circle_circle]
    have hφ2 : D.φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ
    field_simp [hφ2]
  rw [Finset.sum_congr rfl fun c _ => hterm c, hcircle, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  have hswap : (∑ i : Fin 1 ⊕ Fin 3, contravariantPotential D i * D.A i) =
      ∑ k : Fin 1 ⊕ Fin 3, D.A k * contravariantPotential D k :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hswap]
  ring

/-- Componentwise contraction of the inverse metric with the metric on the regular base domain:
`∑ ρ, G^{μρ} G_{ρν} = δ^μ_ν` when `φ ≠ 0`. -/
private lemma kkMetricInv_mul_kkMetric_comp (D : KaluzaKleinData)
    (hx : D.x ∈ D.M.domain) (hφ : D.φ ≠ 0) (μ ν : Fin 1 ⊕ Fin 4) :
    (∑ ρ : Fin 1 ⊕ Fin 4,
      kkMetricInvComp D μ ρ * kkMetricComp D ρ ν) = if μ = ν then 1 else 0 := by
  rcases hμ : baseIndex μ with _ | a
  · have hμc : μ = circleIndex := eq_circleIndex_of_baseIndex_eq_none hμ
    subst hμc
    rcases hν : baseIndex ν with _ | b
    · have hνc : ν = circleIndex := eq_circleIndex_of_baseIndex_eq_none hν
      subst hνc
      simpa using kkMetricInv_mul_kkMetric_circle_circle D hφ
    · have hνb : ν = embedBase b := eq_embedBase_of_baseIndex_eq_some hν
      subst hνb
      simpa using kkMetricInv_mul_kkMetric_circle_base D hx hφ b
  · have hμb : μ = embedBase a := eq_embedBase_of_baseIndex_eq_some hμ
    subst hμb
    rcases hν : baseIndex ν with _ | b
    · have hνc : ν = circleIndex := eq_circleIndex_of_baseIndex_eq_none hν
      subst hνc
      simpa using kkMetricInv_mul_kkMetric_base_circle D a
    · have hνb : ν = embedBase b := eq_embedBase_of_baseIndex_eq_some hν
      subst hνb
      simpa using kkMetricInv_mul_kkMetric_base_base D hx a b

/-- Right-inverse tensor contraction `G^{μρ} G_{ρν} = δ^μ_ν` on the regular base domain when
`φ ≠ 0`. -/
lemma kkMetricInv_contract_tensor (D : KaluzaKleinData) (hx : D.x ∈ D.M.domain)
    (hφ : D.φ ≠ 0) :
    permT id (IsReindexing.auto)
      {kkMetricInv D | μ ρ ⊗ kkMetricTensor D | ρ ν}ᵀ =
        unitTensor (S := realLorentzTensor 4) .down := by
  apply (Tensor.basis _).repr.injective
  ext b
  rw [CoordinateMetric.contr_ginv_g_basis_repr, realLorentzTensor.unitTensor_repr_apply]
  simp only [kkMetricInv_basis_repr_apply, kkMetricTensor_basis_repr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact kkMetricInv_mul_kkMetric_comp D hx hφ (b 0) (b 1)

/-- Left-inverse tensor contraction `G_{μρ} G^{ρν} = δ_μ^ν` on the regular base domain when
`φ ≠ 0`. -/
lemma kkMetricTensor_contract_inv (D : KaluzaKleinData) (hx : D.x ∈ D.M.domain)
    (hφ : D.φ ≠ 0) :
    permT id (IsReindexing.auto)
      {kkMetricTensor D | μ ρ ⊗ kkMetricInv D | ρ ν}ᵀ =
        unitTensor (S := realLorentzTensor 4) .up := by
  apply (Tensor.basis _).repr.injective
  ext b
  rw [CoordinateMetric.contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply]
  simp only [kkMetricInv_basis_repr_apply, kkMetricTensor_basis_repr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ ρ : Fin 1 ⊕ Fin 4,
      kkMetricComp D (b 0) ρ * kkMetricInvComp D ρ (b 1) =
        kkMetricInvComp D (b 1) ρ * kkMetricComp D ρ (b 0) := by
    intro ρ
    rw [kkMetricComp_symm D (b 0) ρ, kkMetricInvComp_symm D hx ρ (b 1)]
    ring
  rw [Finset.sum_congr rfl fun ρ _ => hterm ρ,
    kkMetricInv_mul_kkMetric_comp D hx hφ (b 1) (b 0)]
  simp [eq_comm]

end KaluzaKlein

end Modified

end GeneralRelativity
