/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Cauchy.CovariantDerivTensor2
public import PhyslibAlpha.Relativity.General.Riemann.Basic
public import PhyslibAlpha.Relativity.General.Ricci.Scalar

/-!

# The initial value problem: constraint equations

## i. Overview

The Hamiltonian and momentum constraints on a three-dimensional Cauchy slice represented inside the
current `SpaceTime 3` Lorentz-tensor geometry. Initial data consist of a spatial metric tensor
`h ∈ ℝT[3, .down, .down]`, its inverse tensor `h⁻¹ ∈ ℝT[3, .up, .up]`, the spatial curvature
`R3 : RiemannTensor 3`, and a symmetric extrinsic-curvature tensor `K ∈ ℝT[3, .down, .down]`.
Spatial components are the `Sum.inr` components of these Lorentz tensors.

The normal components of `G = 0` impose the Hamiltonian constraint
`H = ³R + (tr K)² - K_ij K^ij = 0` and the momentum constraint
`M_i = h^{jk}(∇_j K_{ik} - ∇_i K_{jk}) = 0`. The connection is the time-indexed tensor-valued field
`Γ : SpaceTime 3 → ChristoffelTensor`; no matrix representation of a tensor is used.

## ii. Key results

- `InitialData`, `InitialData.hamiltonianConstraint`, `InitialData.momentumConstraint`,
  `InitialData.IsVacuumData` : tensor-based Cauchy data and vacuum constraint equations.
- `InitialData.hamiltonianConstraint_eq_ricciScalar_of_K_zero` : time-symmetric reduction.
- `InitialData.hamiltonianConstraint_eq_of_trace_zero` : maximal-slicing reduction.
- `InitialData.momentumConstraint_zero_of_covariantDeriv_zero` : vanishing momentum constraint
  under `∇K = 0`.

## iii. Table of contents

- A. Tensor components and initial data
- B. Constraint equations and reductions

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 10 (Sec. 10.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 21.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 4
  (https://arxiv.org/pdf/gr-qc/9712019#page=104). [ref: Carroll1997]
-/

@[expose] public section

-- The namespace deliberately mirrors the structure name (`InitialData`).
set_option linter.dupNamespace false

open GeneralRelativity
open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace GeneralRelativity.InitialData

/-! ## A. Tensor components and initial data -/

/-- Standard-basis component `T_{μν}` of a covariant `(0, 2)` Lorentz tensor. -/
noncomputable def tensorCovComp {d : ℕ} (T : ℝT[d, .down, .down])
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis (S := realLorentzTensor d) ![.down, .down]).repr T ![μ, ν]

/-- Standard-basis component `T^{μν}` of a contravariant `(2, 0)` Lorentz tensor. -/
noncomputable def tensorContraComp {d : ℕ} (T : ℝT[d, .up, .up])
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis (S := realLorentzTensor d) ![.up, .up]).repr T ![μ, ν]

@[simp] lemma tensorCovComp_zero {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) :
    tensorCovComp (0 : ℝT[d, .down, .down]) μ ν = 0 := by
  simp [tensorCovComp]

@[simp] lemma tensorContraComp_zero {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) :
    tensorContraComp (0 : ℝT[d, .up, .up]) μ ν = 0 := by
  simp [tensorContraComp]

/-- Initial data on a three-dimensional spatial slice: the induced spatial metric tensor `h`,
its inverse `h⁻¹`, the spatial Riemann curvature tensor `R3`, and the symmetric
extrinsic-curvature tensor `K`. -/
structure InitialData where
  /-- Induced spatial metric tensor `h_{ij}` on the slice. -/
  h : ℝT[3, .down, .down]
  /-- Inverse spatial metric tensor `h^{ij}` on the slice. -/
  hinv : ℝT[3, .up, .up]
  /-- Spatial Riemann curvature tensor of the slice. -/
  R3 : RiemannTensor 3
  /-- Symmetric extrinsic-curvature tensor `K_{ij}`. -/
  K : ℝT[3, .down, .down]
  /-- Symmetry of the extrinsic-curvature tensor. -/
  Ksymm : {K | μ ν = K | ν μ}ᵀ

-- The generated injectivity and `sizeOf` lemmas simplify through the tensor-valued field, where
-- `simp` exhausts its recursion budget; they are not useful rewrite rules in this form.
attribute [nolint simpNF] InitialData.mk.injEq InitialData.mk.sizeOf_spec

namespace InitialData

/-- Spatial component `h^{ij}` of the inverse induced metric. -/
noncomputable def hinvComp (D : InitialData) (i j : Fin 3) : ℝ :=
  tensorContraComp D.hinv (Sum.inr i) (Sum.inr j)

/-- Spatial component `K_{ij}` of the extrinsic curvature. -/
noncomputable def KComp (D : InitialData) (i j : Fin 3) : ℝ :=
  tensorCovComp D.K (Sum.inr i) (Sum.inr j)

/-- Trace `h^{ij} K_{ij}` of the extrinsic curvature. -/
noncomputable def metricTrace (D : InitialData) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, D.hinvComp i j * D.KComp i j

/-- Squared norm `K_{ij} K^{ij}` of the extrinsic curvature against `h^{ij}`. -/
noncomputable def extrinsicNormSq (D : InitialData) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
    D.hinvComp i k * D.hinvComp j l * D.KComp i j * D.KComp k l

/-- Spatial scalar curvature `³R` traced from `R3` with the inverse spatial metric. -/
noncomputable def spatialRicciScalar (D : InitialData) : ℝ :=
  ricciScalarOfRiemann (fun μ ν => tensorContraComp D.hinv μ ν) D.R3

/-! ## B. Constraint equations and reductions -/

/-- The Hamiltonian (energy) constraint `H = ³R + (tr K)² - K_{ij} K^{ij}`. -/
noncomputable def hamiltonianConstraint (D : InitialData) : ℝ :=
  D.spatialRicciScalar + (D.metricTrace) ^ 2 - D.extrinsicNormSq

/-- The momentum constraint `M_i = h^{jk}(∇_j K_{ik} - ∇_i K_{jk})` using the spatial
components of the Lorentz-tensor covariant derivative. -/
noncomputable def momentumConstraint (D : InitialData)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down]) (i : Fin 3) : ℝ :=
  (∑ j : Fin 3, ∑ k : Fin 3,
    D.hinvComp j k *
      tensorCovComp
        (covariantDerivTensor2 Γ dK (fun _ => D.K)
          (Sum.inr j) 0) (Sum.inr i) (Sum.inr k))
    - ∑ j : Fin 3, ∑ k : Fin 3,
        D.hinvComp j k *
          tensorCovComp
            (covariantDerivTensor2 Γ dK (fun _ => D.K)
              (Sum.inr i) 0) (Sum.inr j) (Sum.inr k)

/-- Combined predicate stating that the data satisfy both vacuum constraints. -/
def IsVacuumData (D : InitialData)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down]) : Prop :=
  D.hamiltonianConstraint = 0 ∧ ∀ i : Fin 3, D.momentumConstraint Γ dK i = 0

/-- At a moment of time symmetry (`K = 0`), the Hamiltonian constraint reduces to the spatial
scalar curvature `³R`. -/
lemma hamiltonianConstraint_eq_ricciScalar_of_K_zero (D : InitialData) (hK : D.K = 0) :
    D.hamiltonianConstraint = D.spatialRicciScalar := by
  simp [hamiltonianConstraint, metricTrace, extrinsicNormSq, KComp, tensorCovComp, hK]

/-- At a moment of time symmetry (`K = 0`), vanishing Hamiltonian constraint is equivalent to
scalar flatness. -/
lemma hamiltonianConstraint_zero_iff_ricciScalar_zero_of_K_zero (D : InitialData)
    (hK : D.K = 0) : D.hamiltonianConstraint = 0 ↔ D.spatialRicciScalar = 0 := by
  rw [hamiltonianConstraint_eq_ricciScalar_of_K_zero D hK]

/-- Under maximal slicing (`tr K = 0`), the Hamiltonian constraint becomes
`H = ³R - K_{ij} K^{ij}`. -/
lemma hamiltonianConstraint_eq_of_trace_zero (D : InitialData)
    (htr : D.metricTrace = 0) :
    D.hamiltonianConstraint = D.spatialRicciScalar - D.extrinsicNormSq := by
  simp [hamiltonianConstraint, htr]

/-- On a scalar-flat slice, `H = 0` forces `(tr K)² = K_{ij} K^{ij}`. -/
lemma trace_sq_eq_of_hamiltonianConstraint_zero (D : InitialData)
    (hH : D.hamiltonianConstraint = 0) (hR : D.spatialRicciScalar = 0) :
    (D.metricTrace) ^ 2 = D.extrinsicNormSq := by
  simp only [hamiltonianConstraint, hR, zero_add] at hH
  linarith

/-- If the spatial covariant derivative `∇K` vanishes, the momentum constraint holds
identically. -/
lemma momentumConstraint_zero_of_covariantDeriv_zero (D : InitialData)
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (hdK : ∀ (μ : Fin 1 ⊕ Fin 3) (i j : Fin 3),
      tensorCovComp
        (covariantDerivTensor2 Γ dK (fun _ => D.K) μ 0)
        (Sum.inr i) (Sum.inr j) = 0) :
    ∀ i : Fin 3, D.momentumConstraint Γ dK i = 0 := by
  intro i
  simp [momentumConstraint, hdK]

end InitialData

end GeneralRelativity.InitialData
