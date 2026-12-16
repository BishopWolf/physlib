/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# Upper-unitriangular vielbein factorization of the Kaluza–Klein metric

Congruence factorization `G = U diag(g4, φ²) Uᵀ` with `det U = 1`.

## i. Overview

Expressing the five-dimensional Kaluza–Klein metric as the tensor congruence
`kkMetricTensor D = kkTriangularConjTensor D.A (kkBlockDiagTensor D.M D.x D.φ)` isolates the
gauge potential into the upper-unitriangular shearing frame `kkTriangularTensor` and the
block-diagonal core `kkBlockDiagTensor`. The base block is built from the upstream
`CoordinateMetric.gComp D.x`, and the fifth direction is the compact-circle index `circleIndex`
of `Fin 1 ⊕ Fin 4`. The five-dimensional volume density is
`√(-det G) = |φ| √(-det g)`.

## ii. Key results

- `kkTriangularComp`, `kkTriangularTensor`, `kkBlockDiagComp`, `kkBlockDiagTensor` : the frame and
  block-diagonal core as real Lorentz tensors on `SpaceTime 4`.
- `kkTriangularConjTensor`, `kkMetricTensor_eq_triangular_conj` : tensor congruence factorization
  `G = U B Uᵀ`.
- `kkVolumeDensity`, `kkVolumeDensity_sq`, `kkVolumeDensity_eq_abs_mul_sqrt` : the
  five-dimensional volume density `√(-det G)`.

## iii. Table of contents

- A. Triangular factorization and determinant
- B. Determinant and volume element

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

namespace GeneralRelativity.Modified.KaluzaKlein

open CoordinateMetric TensorSpecies Tensor
open scoped SpaceTime realLorentzTensor

/-!

## A. Triangular factorization and determinant

Factoring the gauge potential `A_μ` into a unitriangular shear matrix isolates the determinant
contribution of the fifth-dimensional dilaton `φ`.

-/

/-- Components of the upper-unitriangular Kaluza–Klein frame `U` with `U_{μ4} = A_μ` and `1`
on the diagonal. -/
def kkTriangularComp (A : Lorentz.Vector 3) (μ ν : Fin 1 ⊕ Fin 4) : ℝ :=
  if μ = ν then 1
  else if ν = circleIndex then
    match baseIndex μ with
    | some a => A a
    | none => 0
  else 0

/-- The upper-unitriangular frame as a mixed `(1, 1)` real Lorentz tensor on `SpaceTime 4`. -/
noncomputable def kkTriangularTensor (A : Lorentz.Vector 3) : ℝT[4, .up, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 4) ![.up, .down] fun b =>
    kkTriangularComp A (b 0) (b 1)

/-- Standard-basis components of `kkTriangularTensor` are the frame components. -/
@[simp] lemma kkTriangularTensor_basis_repr_apply (A : Lorentz.Vector 3)
    (b : ComponentIdx (S := realLorentzTensor 4) ![.up, .down]) :
    (Tensor.basis (S := realLorentzTensor 4) ![.up, .down]).repr
        (kkTriangularTensor A) b =
      kkTriangularComp A (b 0) (b 1) := by
  rw [← Tensor.componentMap_eq_repr, kkTriangularTensor,
    Tensor.componentMap_ofComponents]

/-- Components of the block-diagonal five-dimensional core `diag(g4, φ²)` built from a base
`CoordinateMetric 3` at `x : SpaceTime 3` and dilaton `φ`. -/
noncomputable def kkBlockDiagComp (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ)
    (μ ν : Fin 1 ⊕ Fin 4) : ℝ :=
  match baseIndex μ, baseIndex ν with
  | some a, some b => C.gComp x a b
  | some _, none => 0
  | none, some _ => 0
  | none, none => φ ^ 2

/-- The block-diagonal core `diag(g4, φ²)` as a covariant `(0, 2)` real Lorentz tensor on
`SpaceTime 4`. -/
noncomputable def kkBlockDiagTensor (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ) :
    ℝT[4, .down, .down] :=
  covTensorOfComp (kkBlockDiagComp C x φ)

/-- Standard-basis components of `kkBlockDiagTensor` are the block-diagonal core components. -/
@[simp] lemma kkBlockDiagTensor_basis_repr_apply
    (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ)
    (b : ComponentIdx (S := realLorentzTensor 4) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr
        (kkBlockDiagTensor C x φ) b =
      kkBlockDiagComp C x φ (b 0) (b 1) := by
  simp [kkBlockDiagTensor]

/-- Congruence `U B Uᵀ` of a covariant `(0, 2)` real Lorentz tensor on `SpaceTime 4` by the
upper-unitriangular frame. -/
noncomputable def kkTriangularConjTensor (A : Lorentz.Vector 3)
    (B : ℝT[4, .down, .down]) : ℝT[4, .down, .down] :=
  covTensorOfComp fun μ ν =>
    ∑ ρ : Fin 1 ⊕ Fin 4, ∑ σ : Fin 1 ⊕ Fin 4,
      kkTriangularComp A μ ρ *
        (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr B ![ρ, σ] *
          kkTriangularComp A ν σ

/-- Standard-basis components of `kkTriangularConjTensor` expand the congruence. -/
@[simp] lemma kkTriangularConjTensor_basis_repr_apply (A : Lorentz.Vector 3)
    (B : ℝT[4, .down, .down])
    (b : ComponentIdx (S := realLorentzTensor 4) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr
        (kkTriangularConjTensor A B) b =
      ∑ ρ : Fin 1 ⊕ Fin 4, ∑ σ : Fin 1 ⊕ Fin 4,
        kkTriangularComp A (b 0) ρ *
          (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr B ![ρ, σ] *
            kkTriangularComp A (b 1) σ := by
  simp [kkTriangularConjTensor]

@[simp] lemma kkTriangularComp_base_base (A : Lorentz.Vector 3) (a b : Fin 1 ⊕ Fin 3) :
    kkTriangularComp A (embedBase a) (embedBase b) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [kkTriangularComp]
  · simp [kkTriangularComp, hab]

@[simp] lemma kkTriangularComp_base_circle (A : Lorentz.Vector 3) (a : Fin 1 ⊕ Fin 3) :
    kkTriangularComp A (embedBase a) circleIndex = A a := by
  simp [kkTriangularComp, baseIndex_embedBase]

@[simp] lemma kkTriangularComp_circle_base (A : Lorentz.Vector 3) (b : Fin 1 ⊕ Fin 3) :
    kkTriangularComp A circleIndex (embedBase b) = 0 := by
  simp [kkTriangularComp]

@[simp] lemma kkTriangularComp_circle_circle (A : Lorentz.Vector 3) :
    kkTriangularComp A circleIndex circleIndex = 1 := by
  simp [kkTriangularComp]

@[simp] lemma kkBlockDiagComp_base_base (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ)
    (a b : Fin 1 ⊕ Fin 3) :
    kkBlockDiagComp C x φ (embedBase a) (embedBase b) = C.gComp x a b := by
  simp [kkBlockDiagComp, baseIndex_embedBase]

@[simp] lemma kkBlockDiagComp_base_circle (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ)
    (a : Fin 1 ⊕ Fin 3) :
    kkBlockDiagComp C x φ (embedBase a) circleIndex = 0 := by
  simp [kkBlockDiagComp, baseIndex_embedBase, baseIndex_circleIndex]

@[simp] lemma kkBlockDiagComp_circle_base (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ)
    (b : Fin 1 ⊕ Fin 3) :
    kkBlockDiagComp C x φ circleIndex (embedBase b) = 0 := by
  simp [kkBlockDiagComp, baseIndex_embedBase, baseIndex_circleIndex]

@[simp] lemma kkBlockDiagComp_circle_circle (C : CoordinateMetric 3) (x : SpaceTime 3)
    (φ : ℝ) :
    kkBlockDiagComp C x φ circleIndex circleIndex = φ ^ 2 := by
  simp [kkBlockDiagComp, baseIndex_circleIndex]

private lemma sum_triangular_base (A : Lorentz.Vector 3) (a : Fin 1 ⊕ Fin 3)
    (f : Fin 1 ⊕ Fin 4 → ℝ) :
    (∑ ρ : Fin 1 ⊕ Fin 4, kkTriangularComp A (embedBase a) ρ * f ρ) =
      f (embedBase a) + A a * f circleIndex := by
  rw [sum_fin_one_add_four]
  have hbase : (∑ c : Fin 1 ⊕ Fin 3,
      kkTriangularComp A (embedBase a) (embedBase c) * f (embedBase c)) =
      f (embedBase a) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      have hac : a ≠ c := Ne.symm hca
      simp [kkTriangularComp_base_base, hac]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hbase, kkTriangularComp_base_circle]

private lemma sum_triangular_circle (A : Lorentz.Vector 3) (f : Fin 1 ⊕ Fin 4 → ℝ) :
    (∑ ρ : Fin 1 ⊕ Fin 4, kkTriangularComp A circleIndex ρ * f ρ) = f circleIndex := by
  rw [sum_fin_one_add_four]
  simp

private lemma sum_blockDiag_base (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ)
    (a : Fin 1 ⊕ Fin 3) (f : Fin 1 ⊕ Fin 4 → ℝ) :
    (∑ σ : Fin 1 ⊕ Fin 4, kkBlockDiagComp C x φ (embedBase a) σ * f σ) =
      ∑ b : Fin 1 ⊕ Fin 3, C.gComp x a b * f (embedBase b) := by
  rw [sum_fin_one_add_four]
  simp

private lemma sum_blockDiag_circle (C : CoordinateMetric 3) (x : SpaceTime 3) (φ : ℝ)
    (f : Fin 1 ⊕ Fin 4 → ℝ) :
    (∑ σ : Fin 1 ⊕ Fin 4, kkBlockDiagComp C x φ circleIndex σ * f σ) =
      φ ^ 2 * f circleIndex := by
  rw [sum_fin_one_add_four]
  simp

private lemma sum_blockDiag_base_triangular_base (D : KaluzaKleinData)
    (a c : Fin 1 ⊕ Fin 3) :
    (∑ σ : Fin 1 ⊕ Fin 4,
      kkBlockDiagComp D.M D.x D.φ (embedBase a) σ *
        kkTriangularComp D.A (embedBase c) σ) = D.M.gComp D.x a c := by
  rw [sum_blockDiag_base]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hbc
    have hcb : c ≠ b := Ne.symm hbc
    simp [hcb]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

private lemma sum_blockDiag_circle_triangular_base (D : KaluzaKleinData)
    (c : Fin 1 ⊕ Fin 3) :
    (∑ σ : Fin 1 ⊕ Fin 4,
      kkBlockDiagComp D.M D.x D.φ circleIndex σ *
        kkTriangularComp D.A (embedBase c) σ) = D.φ ^ 2 * D.A c := by
  rw [sum_blockDiag_circle]
  simp

private lemma sum_blockDiag_base_triangular_circle (D : KaluzaKleinData)
    (a : Fin 1 ⊕ Fin 3) :
    (∑ σ : Fin 1 ⊕ Fin 4,
      kkBlockDiagComp D.M D.x D.φ (embedBase a) σ *
        kkTriangularComp D.A circleIndex σ) = 0 := by
  rw [sum_blockDiag_base]
  simp

private lemma sum_blockDiag_circle_triangular_circle (D : KaluzaKleinData) :
    (∑ σ : Fin 1 ⊕ Fin 4,
      kkBlockDiagComp D.M D.x D.φ circleIndex σ *
        kkTriangularComp D.A circleIndex σ) = D.φ ^ 2 := by
  rw [sum_blockDiag_circle]
  simp

/-- Component form of the congruence factorization `G = U B Uᵀ` at `(μ, ν)`. -/
private lemma kkTriangularConjTensor_comp (D : KaluzaKleinData)
    (μ ν : Fin 1 ⊕ Fin 4) :
    (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr
        (kkTriangularConjTensor D.A (kkBlockDiagTensor D.M D.x D.φ)) ![μ, ν] =
      kkMetricComp D μ ν := by
  simp only [kkTriangularConjTensor_basis_repr_apply,
    kkBlockDiagTensor_basis_repr_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinner : ∀ ρ : Fin 1 ⊕ Fin 4,
      (∑ σ : Fin 1 ⊕ Fin 4,
        kkTriangularComp D.A μ ρ * kkBlockDiagComp D.M D.x D.φ ρ σ *
          kkTriangularComp D.A ν σ) =
        kkTriangularComp D.A μ ρ *
          (∑ σ : Fin 1 ⊕ Fin 4,
            kkBlockDiagComp D.M D.x D.φ ρ σ * kkTriangularComp D.A ν σ) := by
    intro ρ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  simp_rw [hinner]
  rcases hμ : baseIndex μ with _ | a
  · have hμc : μ = circleIndex := eq_circleIndex_of_baseIndex_eq_none hμ
    subst hμc
    rw [sum_triangular_circle]
    rcases hν : baseIndex ν with _ | c
    · have hνc : ν = circleIndex := eq_circleIndex_of_baseIndex_eq_none hν
      subst hνc
      rw [sum_blockDiag_circle_triangular_circle]
      simp [kkMetricComp, baseIndex_circleIndex]
    · have hνb : ν = embedBase c := eq_embedBase_of_baseIndex_eq_some hν
      subst hνb
      rw [sum_blockDiag_circle_triangular_base]
      simp [kkMetricComp, baseIndex_embedBase, baseIndex_circleIndex]
  · have hμb : μ = embedBase a := eq_embedBase_of_baseIndex_eq_some hμ
    subst hμb
    rw [sum_triangular_base]
    rcases hν : baseIndex ν with _ | c
    · have hνc : ν = circleIndex := eq_circleIndex_of_baseIndex_eq_none hν
      subst hνc
      rw [sum_blockDiag_base_triangular_circle D a,
        sum_blockDiag_circle_triangular_circle D]
      simp [kkMetricComp, baseIndex_embedBase, baseIndex_circleIndex]
      ring
    · have hνb : ν = embedBase c := eq_embedBase_of_baseIndex_eq_some hν
      subst hνb
      rw [sum_blockDiag_base_triangular_base D a c,
        sum_blockDiag_circle_triangular_base D c]
      simp [kkMetricComp, baseIndex_embedBase]
      ring

/-- Tensor congruence factorization `kkMetricTensor D = U B Uᵀ` with the tensor-valued
upper-unitriangular frame and block-diagonal core. -/
lemma kkMetricTensor_eq_triangular_conj (D : KaluzaKleinData) :
    kkMetricTensor D =
      kkTriangularConjTensor D.A (kkBlockDiagTensor D.M D.x D.φ) := by
  apply (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr.injective
  ext b
  have hb : b = ![b 0, b 1] := by
    ext i; fin_cases i <;> rfl
  rw [hb, kkTriangularConjTensor_comp D (b 0) (b 1),
    kkMetricTensor_basis_repr_apply]
  simp

/-- Structure form of `kkMetricTensor_eq_triangular_conj`, acting on a `KaluzaKleinData`. -/
lemma KaluzaKleinData.metricTensor_eq_triangular_conj (D : KaluzaKleinData) :
    kkMetricTensor D =
      kkTriangularConjTensor D.A (kkBlockDiagTensor D.M D.x D.φ) :=
  kkMetricTensor_eq_triangular_conj D

/-!

## B. Determinant and volume element

The unit-determinant congruence leaves the determinant of the block-diagonal core, whose base block
is the four-dimensional metric and whose fifth entry is `φ²`. The resulting volume density is
`√(-det G) = |φ| √(-det g)`.

-/

/-- Five-dimensional volume density `√(-det G)` of the Kaluza–Klein metric. -/
noncomputable def kkVolumeDensity (D : KaluzaKleinData) : ℝ :=
  |D.φ| * Real.sqrt (-(D.M.gMatrix D.x).det)

/-- The five-dimensional volume density of the Kaluza–Klein metric in terms of the four-dimensional
base determinant: `√(-det G) = |φ| √(-det g)` for a Lorentzian-signature base metric. -/
lemma kkVolumeDensity_eq_abs_mul_sqrt (D : KaluzaKleinData) :
    kkVolumeDensity D = |D.φ| * Real.sqrt (-(D.M.gMatrix D.x).det) := rfl

/-- The square of the five-dimensional volume density recovers `-det G = -φ² det g` for a base
metric of Lorentzian signature. -/
lemma kkVolumeDensity_sq (D : KaluzaKleinData)
    (hdet : (D.M.gMatrix D.x).det ≤ 0) :
    kkVolumeDensity D ^ 2 = -(D.φ ^ 2 * (D.M.gMatrix D.x).det) := by
  rw [kkVolumeDensity_eq_abs_mul_sqrt D, mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
  ring

end GeneralRelativity.Modified.KaluzaKlein
