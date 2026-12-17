/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Cauchy.Basic
public import PhyslibAlpha.Relativity.General.Cauchy.ChartSlice
public import PhyslibAlpha.Relativity.General.Cauchy.SpaceChart
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.ToRiemannTensor
public import PhyslibAlpha.Mathematics.Calculus.CoordDeriv

/-!

# Spatial curvature and constraint operators

Spatial Christoffel symbols, Riemann, Ricci and scalar curvature for a three-dimensional
spatial metric inside the current `SpaceTime 3` tensor formalism, together with the
Hamiltonian and momentum constraint operators built from them.

## i. Overview

A spatial metric field `h : (Fin 3 → ℝ) → ℝT[3, .down, .down]` with inverse `hinv` defines
three-dimensional Christoffel symbols and component curvature tensors. Embedding it into
`SpaceTime 3` with the `-1` time block produces the spacetime coordinate metric used to
package the curvature as a bundled `RiemannTensor` with all algebraic symmetries.

## ii. Key results

- `spatialChristoffelComp` : three-dimensional Christoffel symbols of a spatial metric.
- `spatialRiemannOf`, `spatialRicciOf`, `spatialScalarCurvOf` : component curvature operators.
- `spatialCoordinateMetric`, `spatialRiemannTensorOf` : embedded spacetime coordinate metric and
  bundled three-dimensional Riemann tensor.

## iii. Table of contents

- A. Spatial Christoffel symbols and curvature components
- B. Embedded spacetime metric and bundled Riemann tensor
  - B.1. Projection and slice linear maps

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 10 (Sec. 10.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 21.
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

open GeneralRelativity GeneralRelativity.InitialData GeneralRelativity.CoordinateMetric
open SpaceTime TensorSpecies Tensor realLorentzTensor
open GeneralRelativity.CoordinateCurvature

namespace GeneralRelativity.InitialData

@[simp] lemma tensorCovComp_covTensorOfComp {d : ℕ}
    (f : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (μ ν : Fin 1 ⊕ Fin d) :
    tensorCovComp (CoordinateMetric.covTensorOfComp f) μ ν = f μ ν := by
  change (Tensor.basis (S := realLorentzTensor d) ![.down, .down]).repr
    (CoordinateMetric.covTensorOfComp f) ![μ, ν] = f μ ν
  rw [CoordinateMetric.covTensorOfComp_basis_repr]
  simp

@[simp] lemma tensorContraComp_contraTensorOfComp {d : ℕ}
    (f : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (μ ν : Fin 1 ⊕ Fin d) :
    tensorContraComp (CoordinateMetric.contraTensorOfComp f) μ ν = f μ ν := by
  change (Tensor.basis (S := realLorentzTensor d) ![.up, .up]).repr
    (CoordinateMetric.contraTensorOfComp f) ![μ, ν] = f μ ν
  rw [CoordinateMetric.contraTensorOfComp_basis_repr]
  simp

/-! ## A. Spatial Christoffel symbols and curvature components -/

/-- The spatial projection of a spacetime point onto its three spatial coordinates. -/
noncomputable def spatialProj (x : SpaceTime 3) : Fin 3 → ℝ := fun i => x (Sum.inr i)

/-- Embed a spatial point into `SpaceTime 3` at zero time. -/
noncomputable def spatialEmbed (x : Fin 3 → ℝ) : SpaceTime 3 :=
  spacetimeSlice x

@[simp] lemma spatialProj_spatialEmbed (x : Fin 3 → ℝ) :
    spatialProj (spatialEmbed x) = x := by
  funext i
  rfl

/-- Three-dimensional Christoffel symbols of a spatial metric `h` with inverse `hinv`. -/
noncomputable def spatialChristoffelComp
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (x : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ l : Fin 3, tensorContraComp (hinv x) (Sum.inr k) (Sum.inr l) *
    (coordDeriv i (fun y => tensorCovComp (h y) (Sum.inr j) (Sum.inr l)) x
      + coordDeriv j (fun y => tensorCovComp (h y) (Sum.inr i) (Sum.inr l)) x
      - coordDeriv l (fun y => tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)

/-- Mixed-index spatial Riemann curvature components
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def spatialRiemannOf
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (x : Fin 3 → ℝ) (ρ σ μ ν : Fin 3) : ℝ :=
  coordDeriv μ (fun y => spatialChristoffelComp h hinv y ρ ν σ) x
    - coordDeriv ν (fun y => spatialChristoffelComp h hinv y ρ μ σ) x
    + ∑ l : Fin 3,
      (spatialChristoffelComp h hinv x ρ μ l * spatialChristoffelComp h hinv x l ν σ
        - spatialChristoffelComp h hinv x ρ ν l * spatialChristoffelComp h hinv x l μ σ)

/-- Spatial Ricci tensor components `Ric_{σν} = R^ρ_{σρν}`. -/
noncomputable def spatialRicciOf
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (x : Fin 3 → ℝ) (σ ν : Fin 3) : ℝ :=
  ∑ ρ : Fin 3, spatialRiemannOf h hinv x ρ σ ρ ν

/-- Spatial scalar curvature `R = h^{σν} Ric_{σν}`. -/
noncomputable def spatialScalarCurvOf
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (x : Fin 3 → ℝ) : ℝ :=
  ∑ σ : Fin 3, ∑ ν : Fin 3,
    tensorContraComp (hinv x) (Sum.inr σ) (Sum.inr ν) * spatialRicciOf h hinv x σ ν

/-! ## B. Embedded spacetime metric and bundled Riemann tensor -/

/-- Symmetry and global inverse data of a spatial metric embed into a coordinate metric on
`SpaceTime 3` with time block `-1`. -/
noncomputable def spatialCoordinateMetric
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents
    (fun y μ ν => match μ, ν with
      | Sum.inl _, Sum.inl _ => -1
      | Sum.inr i, Sum.inr j =>
          tensorCovComp (h (spatialProj y)) (Sum.inr i) (Sum.inr j)
      | _, _ => 0)
    (fun y μ ν => match μ, ν with
      | Sum.inl _, Sum.inl _ => -1
      | Sum.inr i, Sum.inr j =>
          tensorContraComp (hinv (spatialProj y)) (Sum.inr i) (Sum.inr j)
      | _, _ => 0)
    Set.univ
    (by
      intro y μ ν
      rcases μ with μ | i <;> rcases ν with ν | j
      · fin_cases μ; fin_cases ν; simp
      · simp
      · simp
      · exact hgSymm (spatialProj y) i j)
    (by
      intro y _ μ ν
      rcases μ with μ | i <;> rcases ν with ν | j
      · fin_cases μ; fin_cases ν; simp [Fintype.sum_sum_type]
      · simp [Fintype.sum_sum_type]
      · simp [Fintype.sum_sum_type]
      · simpa [Fintype.sum_sum_type] using hInv (spatialProj y) i j)

/-- Bundled three-dimensional Riemann tensor of a regular `C²` spatial metric, obtained by
embedding it in `SpaceTime 3` as a coordinate metric with time block `-1`. -/
noncomputable def spatialRiemannTensorOf
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : Fin 3 → ℝ)
    (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x) :
    RiemannTensor 3 :=
  let C := spatialCoordinateMetric h hinv hgSymm hInv
  have hproj : ContDiff ℝ 2 (fun y : SpaceTime 3 => spatialProj y) := by
    rw [contDiff_pi]
    intro i
    exact SpaceTime.contDiff_coord (Sum.inr i) 2
  have hcomp : ∀ i j : Fin 1 ⊕ Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceTime 3 => C.gComp y i j) (spatialEmbed x) := by
    intro i j
    rcases i with i | a <;> rcases j with j | b
    · have hc : (fun y : SpaceTime 3 => C.gComp y (Sum.inl i) (Sum.inl j)) =
          fun _ => (-1 : ℝ) := by
        funext y
        simp [C, spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]
      rw [hc]
      exact contDiffAt_const
    · have hc : (fun y : SpaceTime 3 => C.gComp y (Sum.inl i) (Sum.inr b)) =
          fun _ => (0 : ℝ) := by
        funext y
        simp [C, spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]
      rw [hc]
      exact contDiffAt_const
    · have hc : (fun y : SpaceTime 3 => C.gComp y (Sum.inr a) (Sum.inl j)) =
          fun _ => (0 : ℝ) := by
        funext y
        simp [C, spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]
      rw [hc]
      exact contDiffAt_const
    · have hc : (fun y : SpaceTime 3 => C.gComp y (Sum.inr a) (Sum.inr b)) =
          (fun y : Fin 3 → ℝ =>
            tensorCovComp (h y) (Sum.inr a) (Sum.inr b)) ∘ spatialProj := by
        funext y
        simp [C, spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]
      rw [hc]
      have hc2 := (hgC2 a b).comp (spatialEmbed x) hproj.contDiffAt
      simpa [Function.comp_def, spatialProj_spatialEmbed] using hc2
  C.toRiemannTensorOfC2 (Filter.univ_mem) hcomp

/-! ### B.1. Projection and slice linear maps -/

/-- The continuous linear projection of a spacetime point onto its spatial coordinates. -/
noncomputable def spatialProjCLM : SpaceTime 3 →L[ℝ] SpaceChart where
  toFun := spatialProj
  map_add' x y := by
    funext i
    simp [spatialProj]
  map_smul' c x := by
    funext i
    simp [spatialProj]
  cont := by
    rw [continuous_pi_iff]
    intro i
    exact (Lorentz.Vector.coordCLM (Sum.inr i)).continuous

/-- The continuous linear embedding of spatial coordinates as the `t = 0` slice. -/
noncomputable def spatialEmbedCLM : SpaceChart →L[ℝ] SpaceTime 3 where
  toFun := spatialEmbed
  map_add' x y := by
    apply Lorentz.Vector.ext_of_apply
    intro i
    cases i with
    | inl t => simp [spatialEmbed, spacetimeSlice]
    | inr j => simp [spatialEmbed, spacetimeSlice]
  map_smul' c x := by
    apply Lorentz.Vector.ext_of_apply
    intro i
    cases i with
    | inl t => simp [spatialEmbed, spacetimeSlice]
    | inr j => simp [spatialEmbed, spacetimeSlice]
  cont := by
    apply Lorentz.Vector.continuous_of_apply
    intro μ
    cases μ with
    | inl t =>
        simp only [spatialEmbed, spacetimeSlice]
        exact continuous_const
    | inr j =>
        simpa [spatialEmbed, spacetimeSlice] using
          (continuous_apply j : Continuous fun x : SpaceChart => x j)

lemma spatialProjCLM_apply_basis_inr (i : Fin 3) :
    spatialProjCLM (Lorentz.Vector.basis (Sum.inr i)) = (Pi.single i (1 : ℝ) : SpaceChart) := by
  funext j
  simp [spatialProjCLM, spatialProj, Lorentz.Vector.basis_apply, Pi.single_apply, eq_comm]

/-- Spacetime partial derivatives of functions pulled back from a spatial chart equal
coordinate partial derivatives on the spatial chart. -/
lemma SpaceTime.deriv_spatial_comp (F : SpaceChart → ℝ) (i : Fin 3) (x : SpaceChart)
    (hF : DifferentiableAt ℝ F x) :
    ∂_ (Sum.inr i) (fun y : SpaceTime 3 => F (spatialProj y)) (spatialEmbed x) =
      coordDeriv i F x := by
  have hcomp : HasFDerivAt (fun y : SpaceTime 3 => F (spatialProj y))
      ((fderiv ℝ F x).comp spatialProjCLM) (spatialEmbed x) := by
    have hFx : HasFDerivAt F (fderiv ℝ F x) (spatialProj (spatialEmbed x)) := by
      simpa [spatialProj_spatialEmbed] using hF.hasFDerivAt
    exact hFx.comp (spatialEmbed x) spatialProjCLM.hasFDerivAt
  rw [SpaceTime.deriv_eq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, spatialProjCLM_apply_basis_inr]
  exact (coordDeriv_eq_fderiv hF).symm

/-- Spacetime spatial derivatives at an arbitrary spacetime point equal spatial chart derivatives
at its spatial projection. -/
lemma SpaceTime.deriv_spatial_comp_at (F : SpaceChart → ℝ) (i : Fin 3) (y : SpaceTime 3)
    (hF : DifferentiableAt ℝ F (spatialProj y)) :
    ∂_ (Sum.inr i) (fun z : SpaceTime 3 => F (spatialProj z)) y =
      coordDeriv i F (spatialProj y) := by
  have hcomp : HasFDerivAt (fun z : SpaceTime 3 => F (spatialProj z))
      ((fderiv ℝ F (spatialProj y)).comp spatialProjCLM) y :=
    hF.hasFDerivAt.comp y spatialProjCLM.hasFDerivAt
  rw [SpaceTime.deriv_eq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, spatialProjCLM_apply_basis_inr]
  exact (coordDeriv_eq_fderiv hF).symm

@[simp] lemma spatialCoordinateMetric_gComp_inr
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (i j : Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr i) (Sum.inr j) =
      tensorCovComp (h (spatialProj y)) (Sum.inr i) (Sum.inr j) := by
  simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]

@[simp] lemma spatialCoordinateMetric_ginvComp_inr
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (i j : Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).ginvComp y (Sum.inr i) (Sum.inr j) =
      tensorContraComp (hinv (spatialProj y)) (Sum.inr i) (Sum.inr j) := by
  simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_ginvComp]

@[simp] lemma spatialCoordinateMetric_ginvComp_inr_inl
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (i : Fin 3) (t : Fin 1) :
    (spatialCoordinateMetric h hinv hgSymm hInv).ginvComp y (Sum.inr i) (Sum.inl t) = 0 := by
  simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_ginvComp]

lemma spatialCoordinateMetric_deriv_gComp_inr
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : Fin 3 → ℝ) (i a b : Fin 3)
    (hF : DifferentiableAt ℝ (fun y : Fin 3 → ℝ =>
      tensorCovComp (h y) (Sum.inr a) (Sum.inr b)) x) :
    ∂_ (Sum.inr i) (fun y : SpaceTime 3 =>
        (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr a) (Sum.inr b))
        (spatialEmbed x) =
      coordDeriv i (fun y : Fin 3 → ℝ =>
        tensorCovComp (h y) (Sum.inr a) (Sum.inr b)) x := by
  have hEq : (fun y : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr a) (Sum.inr b)) =
      (fun y : Fin 3 → ℝ => tensorCovComp (h y) (Sum.inr a) (Sum.inr b)) ∘ spatialProj := by
    funext y
    simp
  rw [hEq]
  exact SpaceTime.deriv_spatial_comp _ i x hF


@[simp] lemma spatialCoordinateMetric_gComp_inl_left
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (t : Fin 1) (ν : Fin 1 ⊕ Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inl t) ν =
      match ν with | Sum.inl _ => (-1 : ℝ) | Sum.inr _ => 0 := by
  rcases ν with ν | j
  · fin_cases ν
    simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]
  · simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]

@[simp] lemma spatialCoordinateMetric_gComp_inl_right
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (i : Fin 3) (t : Fin 1) :
    (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr i) (Sum.inl t) = 0 := by
  simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_gComp]

@[simp] lemma spatialCoordinateMetric_ginvComp_inl_left
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (t : Fin 1) (ν : Fin 1 ⊕ Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).ginvComp y (Sum.inl t) ν =
      match ν with | Sum.inl _ => (-1 : ℝ) | Sum.inr _ => 0 := by
  rcases ν with ν | j
  · fin_cases ν
    simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_ginvComp]
  · simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_ginvComp]

@[simp] lemma spatialCoordinateMetric_ginvComp_inl_right
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (i : Fin 3) (t : Fin 1) :
    (spatialCoordinateMetric h hinv hgSymm hInv).ginvComp y (Sum.inr i) (Sum.inl t) = 0 := by
  simp [spatialCoordinateMetric, CoordinateMetric.ofComponents_ginvComp]

/-- A scalar field depending only on the spatial coordinates is constant along any time axis. -/
@[simp] lemma SpaceTime.deriv_inl_spatial_comp (F : SpaceChart → ℝ) (t : Fin 1) (x : SpaceTime 3) :
    ∂_ (Sum.inl t) (fun y : SpaceTime 3 => F (spatialProj y)) x = 0 := by
  rw [SpaceTime.deriv_eq]
  have hbasis : spatialProjCLM (Lorentz.Vector.basis (Sum.inl t)) = 0 := by
    funext i
    simp [spatialProjCLM, spatialProj, Lorentz.Vector.basis_apply]
  by_cases hF : DifferentiableAt ℝ F (spatialProj x)
  · have hcomp : HasFDerivAt (fun y : SpaceTime 3 => F (spatialProj y))
        ((fderiv ℝ F (spatialProj x)).comp spatialProjCLM) x :=
      hF.hasFDerivAt.comp x spatialProjCLM.hasFDerivAt
    rw [hcomp.fderiv]
    simp [ContinuousLinearMap.comp_apply, hbasis]
  · have hGnot : ¬ DifferentiableAt ℝ (fun y : SpaceTime 3 => F (spatialProj y)) x := by
      intro hG
      apply hF
      let x₀ : SpaceChart := spatialProj x
      let v : SpaceTime 3 := spatialEmbed x₀ - x
      have hvproj : spatialProjCLM v = 0 := by
        simp [v, x₀, map_sub, spatialProjCLM, spatialProj_spatialEmbed]
      have hshift : DifferentiableAt ℝ (fun y : SpaceTime 3 => F (spatialProj y))
          (spatialEmbed x₀) := by
        have hτ : DifferentiableAt ℝ (fun w : SpaceTime 3 => w - v)
            (spatialEmbed x₀) := differentiableAt_id.sub_const v
        have hpt : spatialEmbed x₀ - v = x := by simp [v]
        have hG' : DifferentiableAt ℝ (fun y : SpaceTime 3 => F (spatialProj y))
            (spatialEmbed x₀ - v) := by simpa [hpt] using hG
        have hcomp := hG'.comp (spatialEmbed x₀) hτ
        have hcongr : (fun y : SpaceTime 3 => F (spatialProj y)) ∘
            (fun w : SpaceTime 3 => w - v) =
            fun w : SpaceTime 3 => F (spatialProj w) := by
          funext w
          have hs : spatialProj (w - v) = spatialProj w := by
            change spatialProjCLM (w - v) = spatialProjCLM w
            rw [map_sub, hvproj, sub_zero]
          rw [Function.comp_apply, hs]
        rw [hcongr] at hcomp
        exact hcomp
      have hFs : DifferentiableAt ℝ F x₀ := by
        have hcomp := hshift.comp x₀ spatialEmbedCLM.differentiableAt
        have hfun : (fun y : SpaceTime 3 => F (spatialProj y)) ∘ spatialEmbed = F := by
          funext z
          simp [spatialProj_spatialEmbed]
        rwa [hfun] at hcomp
      exact hFs
    rw [fderiv_zero_of_not_differentiableAt hGnot]
    simp

@[simp] lemma SpaceTime.deriv_inl_tensorCovComp_spatialProj
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down]) (a b : Fin 3) (t : Fin 1)
    (y : SpaceTime 3) :
    ∂_ (Sum.inl t) (fun z : SpaceTime 3 =>
      tensorCovComp (h (spatialProj z)) (Sum.inr a) (Sum.inr b)) y = 0 := by
  simpa [Function.comp_def] using SpaceTime.deriv_inl_spatial_comp
    (fun x : SpaceChart => tensorCovComp (h x) (Sum.inr a) (Sum.inr b)) t y

lemma spatialCoordinateMetric_gComp_contDiffAt
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceChart =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x) :
    ∀ i j : Fin 1 ⊕ Fin 3, ContDiffAt ℝ 2 (fun y : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp y i j) (spatialEmbed x) := by
  intro i j
  rcases i with i | a <;> rcases j with j | b
  · have hc : (fun y : SpaceTime 3 =>
        (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inl i) (Sum.inl j)) =
        fun _ => (-1 : ℝ) := by
      funext y; simp
    rw [hc]; exact contDiffAt_const
  · have hc : (fun y : SpaceTime 3 =>
        (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inl i) (Sum.inr b)) =
        fun _ => (0 : ℝ) := by
      funext y; simp
    rw [hc]; exact contDiffAt_const
  · have hc : (fun y : SpaceTime 3 =>
        (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr a) (Sum.inl j)) =
        fun _ => (0 : ℝ) := by
      funext y; simp
    rw [hc]; exact contDiffAt_const
  · have hproj : ContDiff ℝ 2 (fun y : SpaceTime 3 => spatialProj y) := by
      rw [contDiff_pi]
      intro k
      exact SpaceTime.contDiff_coord (Sum.inr k) 2
    have hc : (fun y : SpaceTime 3 =>
          (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr a) (Sum.inr b)) =
        (fun y : SpaceChart =>
          tensorCovComp (h y) (Sum.inr a) (Sum.inr b)) ∘ spatialProj := by
      funext y; simp
    rw [hc]
    have hc2 := (hgC2 a b).comp (spatialEmbed x) hproj.contDiffAt
    simpa [Function.comp_def, spatialProj_spatialEmbed] using hc2

@[simp] lemma spatialCoordinateMetric_deriv_gComp_inl_left
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) (t : Fin 1) (ν : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inl t) ν) x = 0 := by
  have hfun : (fun y : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inl t) ν) =
      fun _ => match ν with | Sum.inl _ => (-1 : ℝ) | Sum.inr _ => 0 := by
    funext y; simp
  rw [hfun, SpaceTime.deriv_const_at]

@[simp] lemma spatialCoordinateMetric_deriv_gComp_inl_right
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) (i : Fin 3) (t : Fin 1) :
    ∂_ μ (fun y : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr i) (Sum.inl t)) x = 0 := by
  have hfun : (fun y : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp y (Sum.inr i) (Sum.inl t)) =
      fun _ => (0 : ℝ) := by
    funext y; simp
  rw [hfun, SpaceTime.deriv_const_at]

@[simp] lemma spatialCoordinateMetric_deriv_gComp_inl_time
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (t : Fin 1) (i j : Fin 3) :
    ∂_ (Sum.inl t) (fun z : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp z (Sum.inr i) (Sum.inr j)) y = 0 := by
  have hfun : (fun z : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp z (Sum.inr i) (Sum.inr j)) =
      (fun z : SpaceChart => tensorCovComp (h z) (Sum.inr i) (Sum.inr j)) ∘ spatialProj := by
    funext z; simp
  rw [hfun]
  simp [Function.comp_def]

lemma spatialCoordinateMetric_domain
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0) :
    (spatialCoordinateMetric h hinv hgSymm hInv).domain = Set.univ := rfl

lemma spatialCoordinateMetric_deriv_gComp_inr_at
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (i a b : Fin 3)
    (hF : DifferentiableAt ℝ (fun z : Fin 3 → ℝ =>
      tensorCovComp (h z) (Sum.inr a) (Sum.inr b)) (spatialProj y)) :
    ∂_ (Sum.inr i) (fun z : SpaceTime 3 =>
        (spatialCoordinateMetric h hinv hgSymm hInv).gComp z (Sum.inr a) (Sum.inr b)) y =
      coordDeriv i (fun z : Fin 3 → ℝ =>
        tensorCovComp (h z) (Sum.inr a) (Sum.inr b)) (spatialProj y) := by
  have hEq : (fun z : SpaceTime 3 =>
      (spatialCoordinateMetric h hinv hgSymm hInv).gComp z (Sum.inr a) (Sum.inr b)) =
      (fun z : Fin 3 → ℝ => tensorCovComp (h z) (Sum.inr a) (Sum.inr b)) ∘ spatialProj := by
    funext z
    simp
  rw [hEq]
  exact SpaceTime.deriv_spatial_comp_at _ i y hF

lemma spatialCoordinateMetric_g_const
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (G : ℝT[3, .down, .down]) (hG : ∀ y : Fin 3 → ℝ, h y = G)
    (x : SpaceChart) (y : SpaceTime 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).g y =
      (spatialCoordinateMetric h hinv hgSymm hInv).g (spatialEmbed x) := by
  apply (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr.injective
  ext b
  rw [CoordinateMetric.g_basis_repr_apply, CoordinateMetric.g_basis_repr_apply]
  generalize b 0 = μ
  generalize b 1 = ν
  rcases μ with t | i <;> rcases ν with s | j
  · simp [spatialCoordinateMetric_gComp_inl_left]
  · simp [spatialCoordinateMetric_gComp_inl_left]
  · simp [spatialCoordinateMetric_gComp_inl_right]
  · rw [spatialCoordinateMetric_gComp_inr, spatialCoordinateMetric_gComp_inr,
      hG (spatialProj y), hG (spatialProj (spatialEmbed x))]

attribute [irreducible] spatialCoordinateMetric

lemma spatialCoordinateMetric_christoffel_inr
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : Fin 3 → ℝ)
    (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)
    (k i j : Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
        (spatialEmbed x) (Sum.inr k) (Sum.inr i) (Sum.inr j) =
      spatialChristoffelComp h hinv x k i j := by
  rw [CoordinateMetric.christoffel_formula]
  have hderiv : ∀ (a b : Fin 3),
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ =>
        tensorCovComp (h y) (Sum.inr a) (Sum.inr b)) x := fun a b =>
    (hgC2 a b).differentiableAt two_ne_zero
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one]
  have htime : (spatialCoordinateMetric h hinv hgSymm hInv).ginvComp (spatialEmbed x)
        (Sum.inr k) (Sum.inl (0 : Fin 1)) = 0 :=
    spatialCoordinateMetric_ginvComp_inr_inl h hinv hgSymm hInv _ k 0
  rw [htime, zero_mul, zero_add, spatialChristoffelComp]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [spatialCoordinateMetric_ginvComp_inr]
  have hd1 := spatialCoordinateMetric_deriv_gComp_inr h hinv hgSymm hInv x i j l (hderiv j l)
  have hd2 := spatialCoordinateMetric_deriv_gComp_inr h hinv hgSymm hInv x j i l (hderiv i l)
  have hd3 := spatialCoordinateMetric_deriv_gComp_inr h hinv hgSymm hInv x l i j (hderiv i j)
  rw [hd1, hd2, hd3]
  simp only [spatialProj_spatialEmbed]


lemma spatialCoordinateMetric_christoffel_inr_at
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3)
    (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ =>
        tensorCovComp (h z) (Sum.inr i) (Sum.inr j)) (spatialProj y))
    (k i j : Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
        y (Sum.inr k) (Sum.inr i) (Sum.inr j) =
      spatialChristoffelComp h hinv (spatialProj y) k i j := by
  rw [CoordinateMetric.christoffel_formula]
  have hderiv : ∀ (a b : Fin 3),
      DifferentiableAt ℝ (fun z : Fin 3 → ℝ =>
        tensorCovComp (h z) (Sum.inr a) (Sum.inr b)) (spatialProj y) := fun a b =>
    (hgC2 a b).differentiableAt two_ne_zero
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one]
  have htime : (spatialCoordinateMetric h hinv hgSymm hInv).ginvComp y
        (Sum.inr k) (Sum.inl (0 : Fin 1)) = 0 :=
    spatialCoordinateMetric_ginvComp_inr_inl h hinv hgSymm hInv y k 0
  rw [htime, zero_mul, zero_add, spatialChristoffelComp]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [spatialCoordinateMetric_ginvComp_inr]
  have hd1 := spatialCoordinateMetric_deriv_gComp_inr_at h hinv hgSymm hInv y i j l (hderiv j l)
  have hd2 := spatialCoordinateMetric_deriv_gComp_inr_at h hinv hgSymm hInv y j i l (hderiv i l)
  have hd3 := spatialCoordinateMetric_deriv_gComp_inr_at h hinv hgSymm hInv y l i j (hderiv i j)
  rw [hd1, hd2, hd3]

@[simp] lemma spatialCoordinateMetric_christoffel_inl_left
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (t : Fin 1) (μ ν : Fin 1 ⊕ Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).christoffel y (Sum.inl t) μ ν = 0 := by
  rw [CoordinateMetric.christoffel_formula]
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one]
  rcases μ with μ | a <;> rcases ν with ν | b
  · fin_cases μ
    fin_cases ν
    simp
  · fin_cases μ
    simp
  · fin_cases ν
    simp
  · simp

@[simp] lemma spatialCoordinateMetric_christoffel_inr_lower_inl
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (y : SpaceTime 3) (k i : Fin 3) (t : Fin 1) :
    (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
      y (Sum.inr k) (Sum.inr i) (Sum.inl t) = 0 := by
  rw [CoordinateMetric.christoffel_formula]
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one]
  simp


lemma spatialCoordinateMetric_hgC2_eventually
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down]) (x : SpaceChart)
    (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceChart =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x) :
    ∀ᶠ y in nhds x, ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun z : SpaceChart =>
        tensorCovComp (h z) (Sum.inr i) (Sum.inr j)) y := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  exact (hgC2 i j).eventually (by norm_num)

lemma spatialCoordinateMetric_christoffel_inr_differentiableAt
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceChart =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)
    (a b c : Fin 3) :
    DifferentiableAt ℝ (fun y : SpaceChart =>
      spatialChristoffelComp h hinv y a b c) x := by
  let C := spatialCoordinateMetric h hinv hgSymm hInv
  have hf : DifferentiableAt ℝ (fun z : SpaceTime 3 =>
      C.christoffel z (Sum.inr a) (Sum.inr b) (Sum.inr c)) (spatialEmbed x) :=
    CoordinateMetric.christoffel_differentiableAt C
      (by rw [show C.domain = Set.univ from spatialCoordinateMetric_domain h hinv hgSymm hInv]; exact Filter.univ_mem)
      (spatialCoordinateMetric_gComp_contDiffAt h hinv hgSymm hInv x hgC2)
      (Sum.inr a) (Sum.inr b) (Sum.inr c)
  have hcomp : DifferentiableAt ℝ (fun y : SpaceChart =>
      C.christoffel (spatialEmbed y) (Sum.inr a) (Sum.inr b) (Sum.inr c)) x :=
    hf.comp x spatialEmbedCLM.differentiableAt
  have heq : (fun y : SpaceChart =>
        C.christoffel (spatialEmbed y) (Sum.inr a) (Sum.inr b) (Sum.inr c))
      =ᶠ[nhds x] fun y : SpaceChart => spatialChristoffelComp h hinv y a b c := by
    filter_upwards [spatialCoordinateMetric_hgC2_eventually h x hgC2] with y hy
    exact spatialCoordinateMetric_christoffel_inr h hinv hgSymm hInv y hy a b c
  exact hcomp.congr_of_eventuallyEq heq.symm

lemma spatialCoordinateMetric_deriv_christoffel_inr
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceChart =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)
    (a b c i : Fin 3) :
    ∂_ (Sum.inr i) (fun y : SpaceTime 3 =>
        (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
          y (Sum.inr a) (Sum.inr b) (Sum.inr c))
        (spatialEmbed x) =
      coordDeriv i (fun y : SpaceChart => spatialChristoffelComp h hinv y a b c) x := by
  let p := spatialEmbed x
  have hev : (fun y : SpaceTime 3 =>
        (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
          y (Sum.inr a) (Sum.inr b) (Sum.inr c))
      =ᶠ[nhds p] (fun y : SpaceChart => spatialChristoffelComp h hinv y a b c) ∘ spatialProj := by
    have hC2ev := spatialCoordinateMetric_hgC2_eventually h x hgC2
    have hproj_tend : Filter.Tendsto spatialProj (nhds p) (nhds x) := by
      have h := spatialProjCLM.continuous.tendsto p
      simpa [spatialProjCLM, p, spatialProj_spatialEmbed] using h
    filter_upwards [hproj_tend.eventually hC2ev] with y hy
    exact spatialCoordinateMetric_christoffel_inr_at h hinv hgSymm hInv
      y hy a b c
  rw [SpaceTime.deriv_congr_nhds (Sum.inr i) hev]
  exact SpaceTime.deriv_spatial_comp
    (fun y : SpaceChart => spatialChristoffelComp h hinv y a b c) i x
    (spatialCoordinateMetric_christoffel_inr_differentiableAt h hinv hgSymm hInv x hgC2 a b c)

lemma spatialCoordinateMetric_riemannComp_inr
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceChart =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)
    (a b c d : Fin 3) :
    (spatialCoordinateMetric h hinv hgSymm hInv).riemannComp
        (spatialEmbed x) (Sum.inr a) (Sum.inr b) (Sum.inr c) (Sum.inr d) =
      spatialRiemannOf h hinv x a b c d := by
  rw [CoordinateMetric.riemannComp_formula, spatialRiemannOf]
  have hd1 := spatialCoordinateMetric_deriv_christoffel_inr
    h hinv hgSymm hInv x hgC2 a d b c
  have hd2 := spatialCoordinateMetric_deriv_christoffel_inr
    h hinv hgSymm hInv x hgC2 a c b d
  rw [hd1, hd2]
  have hsplit : ∀ F : Fin 1 ⊕ Fin 3 → ℝ,
      (∑ l : Fin 1 ⊕ Fin 3, F l) = F (Sum.inl 0) + ∑ l : Fin 3, F (Sum.inr l) := by
    intro F
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  rw [hsplit]
  have hterm : (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
        (spatialEmbed x) (Sum.inr a) (Sum.inr c) (Sum.inl 0) *
      (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
        (spatialEmbed x) (Sum.inl 0) (Sum.inr d) (Sum.inr b) -
      (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
        (spatialEmbed x) (Sum.inr a) (Sum.inr d) (Sum.inl 0) *
      (spatialCoordinateMetric h hinv hgSymm hInv).christoffel
        (spatialEmbed x) (Sum.inl 0) (Sum.inr c) (Sum.inr b) = 0 := by
    simp
  rw [hterm, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [spatialCoordinateMetric_christoffel_inr h hinv hgSymm hInv x hgC2 a c l,
    spatialCoordinateMetric_christoffel_inr h hinv hgSymm hInv x hgC2 l d b,
    spatialCoordinateMetric_christoffel_inr h hinv hgSymm hInv x hgC2 a d l,
    spatialCoordinateMetric_christoffel_inr h hinv hgSymm hInv x hgC2 l c b]


set_option maxHeartbeats 800000 in
/-- The underlying tensor of the bundled spatial Riemann tensor is the covariant coordinate
curvature of the embedded spacetime metric. -/
@[simp] lemma spatialRiemannTensorOf_tensor
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceChart =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x) :
    (spatialRiemannTensorOf h hinv hgSymm hInv x hgC2).tensor =
      (spatialCoordinateMetric h hinv hgSymm hInv).covariantRiemann (spatialEmbed x) := by
  dsimp only [spatialRiemannTensorOf]
  rfl

set_option maxHeartbeats 800000 in
/-- Spatial components of the bundled Riemann tensor agree with the spatial Riemann operator
lowered by the spatial metric. -/
lemma spatialRiemannTensorOf_comp_spatial
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (hgSymm : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h x) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h x) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h x) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv x) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) (hgC2 : ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun y : SpaceChart =>
        tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x)
    (a b c d : Fin 3) :
    (spatialRiemannTensorOf h hinv hgSymm hInv x hgC2).comp
        (Sum.inr a) (Sum.inr b) (Sum.inr c) (Sum.inr d) =
      ∑ e : Fin 3, tensorCovComp (h x) (Sum.inr a) (Sum.inr e) *
        spatialRiemannOf h hinv x e b c d := by
  rw [RiemannTensor.comp, spatialRiemannTensorOf_tensor]
  rw [CoordinateMetric.covariantRiemann_basis_repr_apply,
    CoordinateMetric.covariantRiemannComp_formula]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsplit : ∀ F : Fin 1 ⊕ Fin 3 → ℝ,
      (∑ l : Fin 1 ⊕ Fin 3, F l) = F (Sum.inl 0) + ∑ l : Fin 3, F (Sum.inr l) := by
    intro F
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  rw [hsplit]
  have hzero : (spatialCoordinateMetric h hinv hgSymm hInv).gComp
        (spatialEmbed x) (Sum.inr a) (Sum.inl 0) *
      (spatialCoordinateMetric h hinv hgSymm hInv).riemannComp
        (spatialEmbed x) (Sum.inl 0) (Sum.inr b) (Sum.inr c) (Sum.inr d) = 0 := by
    simp
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro l _
  rw [spatialCoordinateMetric_gComp_inr, spatialProj_spatialEmbed,
    spatialCoordinateMetric_riemannComp_inr h hinv hgSymm hInv x hgC2 l b c d]


lemma spatialRiemannTensorOf_const
    (G : ℝT[3, .down, .down])
    (h : (Fin 3 → ℝ) → ℝT[3, .down, .down])
    (hinv : (Fin 3 → ℝ) → ℝT[3, .up, .up])
    (x : SpaceChart) (hG : ∀ y : Fin 3 → ℝ, h y = G)
    (hgSymm : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      tensorCovComp (h y) (Sum.inr i) (Sum.inr j) =
        tensorCovComp (h y) (Sum.inr j) (Sum.inr i))
    (hInv : ∀ y : Fin 3 → ℝ, ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp (h y) (Sum.inr i) (Sum.inr k) *
        tensorContraComp (hinv y) (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (hgC2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun y : SpaceChart =>
      tensorCovComp (h y) (Sum.inr i) (Sum.inr j)) x) :
    spatialRiemannTensorOf h hinv hgSymm hInv x hgC2 = RiemannTensor.flat 3 := by
  apply RiemannTensor.ext
  rw [spatialRiemannTensorOf_tensor, RiemannTensor.flat_tensor]
  exact CoordinateMetric.covariantRiemann_const
    (spatialCoordinateMetric h hinv hgSymm hInv) (spatialEmbed x)
    (Filter.Eventually.of_forall fun y =>
      spatialCoordinateMetric_g_const h hinv hgSymm hInv G hG x y)

/-- The bundled spatial Riemann tensor of a constant spatial metric is flat. -/
noncomputable def spatialRiemannTensorOfConstMetric
    (G : ℝT[3, .down, .down]) (Ginv : ℝT[3, .up, .up])
    (hgSymm : ∀ i j : Fin 3,
      tensorCovComp G (Sum.inr i) (Sum.inr j) =
        tensorCovComp G (Sum.inr j) (Sum.inr i))
    (hInv : ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp G (Sum.inr i) (Sum.inr k) *
        tensorContraComp Ginv (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) : RiemannTensor 3 :=
  spatialRiemannTensorOf (fun _ => G) (fun _ => Ginv)
    (fun _ => hgSymm) (fun _ => hInv) x (fun _ _ => contDiffAt_const)

/-- The constant-metric bundled spatial Riemann tensor is flat. -/
lemma spatialRiemannTensorOfConstMetric_eq_flat
    (G : ℝT[3, .down, .down]) (Ginv : ℝT[3, .up, .up])
    (hgSymm : ∀ i j : Fin 3,
      tensorCovComp G (Sum.inr i) (Sum.inr j) =
        tensorCovComp G (Sum.inr j) (Sum.inr i))
    (hInv : ∀ i j : Fin 3,
      (∑ k : Fin 3, tensorCovComp G (Sum.inr i) (Sum.inr k) *
        tensorContraComp Ginv (Sum.inr k) (Sum.inr j)) =
          if i = j then 1 else 0)
    (x : SpaceChart) :
    spatialRiemannTensorOfConstMetric G Ginv hgSymm hInv x = RiemannTensor.flat 3 :=
  spatialRiemannTensorOf_const G (fun _ => G) (fun _ => Ginv) x
    (fun _ => rfl) (fun _ => hgSymm) (fun _ => hInv) (fun _ _ => contDiffAt_const)


end GeneralRelativity.InitialData
