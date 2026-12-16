/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# Compact-circle diffeomorphisms and `U(1)` gauge transformations

Volume-preserving 5D coordinate shifts `x'^4 = x^4 + λ(x^μ)` induce the electromagnetic gauge
transformation `A_μ ↦ A_μ + ∂_μ λ` on the Kaluza–Klein metric.

## i. Overview

A coordinate diffeomorphism shifting the compact fifth coordinate `x^4` by a scalar function
`λ(x^μ)` induces a mixed `(1, 1)` Jacobian tensor `kkGaugeJacobianTensor` with components
`kkGaugeJacobianComp`. Its pullback `kkGaugePullbackMetric` of `kkMetricTensor D` equals
`kkMetricTensor (D.gaugeShift ∂λ)`. Here the base coordinates are the upstream `SpaceTime 3`
indices `Fin 1 ⊕ Fin 3`, embedded in the five-dimensional index set `Fin 1 ⊕ Fin 4` with
compact-circle index `circleIndex`. For a spacetime-dependent potential `A_μ(x)`, the Maxwell
field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` is antisymmetric and invariant under the gauge shift
`A_μ ↦ A_μ + ∂_μ λ` by Schwarz symmetry of mixed partial derivatives.

## ii. Key results

- `kkGaugeJacobianComp`, `kkGaugeJacobianTensor`, `kkGaugeJacobianTensor_basis_repr_apply` :
  the Jacobian components and the mixed real Lorentz tensor of the compact-circle shift.
- `kkGaugePullbackMetric`, `kkGaugeJacobianTensor_pullback` : tensor pullback equivalence with
  `U(1)` gauge transformations.
- `maxwellFieldStrength`, `maxwellFieldStrength_antisymm` : Maxwell field strength
  `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` and its antisymmetry.
- `gaugePotentialShift`, `maxwellFieldStrength_gaugeShift`, `maxwellFieldTensor_gaugeShift` :
  the potential gauge shift and gauge invariance of the Maxwell field.
- `maxwellFieldTensor`, `maxwellFieldTensor_components` : the Maxwell field strength as a
  covariant real Lorentz tensor.

## iii. Table of contents

- A. Compact-circle diffeomorphisms and U(1) gauge transformations
- B. Maxwell field strength and gauge invariance

## iv. References

* Theodor Kaluza, *Zum Unitätsproblem der Physik*, *Sitzungsberichte der Preußischen Akademie der
  Wissenschaften zu Berlin, Mathematisch-Physikalische Klasse* (1921), pp. 966-972.
  [ref: Kaluza1921]
* Oskar Klein, *Quantentheorie und fünfdimensionale Relativitätstheorie*, *Zeitschrift für Physik*
  37, pp. 895-906 (1926), Sec. 1-2. [ref: Klein1926]
* Oskar Klein, *The Atomicity of Electricity as a Quantum Theory Law*, *Nature* 118, p. 516 (1926).
  [ref: Klein1926Nature]
* J. M. Overduin and P. S. Wesson, *Kaluza-Klein Gravity*, *Physics Reports* 283, pp. 303-380
  (1997), Sec. 2 (https://arxiv.org/pdf/gr-qc/9805018#page=8). [ref: OverduinWesson1997]
-/

@[expose] public section

namespace GeneralRelativity.Modified.KaluzaKlein

open CoordinateMetric TensorSpecies Tensor
open scoped SpaceTime realLorentzTensor

/-!

## A. Compact-circle diffeomorphisms and U(1) gauge transformations

Volume-preserving shifts along the compact fifth circle act on the five-dimensional metric by
shifting the four-dimensional electromagnetic potential `A_μ ↦ A_μ + ∂_μ λ`.

-/

/-- Components `(∂x'^A / ∂x^B)` of the Jacobian of a five-dimensional compact-circle coordinate
shift `x'^4 = x^4 + λ(x^μ)` with four-dimensional gradient `dlam_μ = ∂_μ λ`. -/
def kkGaugeJacobianComp (dlam : Fin 1 ⊕ Fin 3 → ℝ)
    (μ ν : Fin 1 ⊕ Fin 4) : ℝ :=
  if μ = ν then 1
  else if μ = circleIndex then
    match baseIndex ν with
    | some a => dlam a
    | none => 0
  else 0

/-- The compact-circle shift Jacobian as a mixed `(1, 1)` real Lorentz tensor on
`SpaceTime 4`. -/
noncomputable def kkGaugeJacobianTensor (dlam : Fin 1 ⊕ Fin 3 → ℝ) :
    ℝT[4, .up, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 4) ![.up, .down] fun b =>
    kkGaugeJacobianComp dlam (b 0) (b 1)

/-- Standard-basis components of `kkGaugeJacobianTensor` are the Jacobian components. -/
@[simp] lemma kkGaugeJacobianTensor_basis_repr_apply
    (dlam : Fin 1 ⊕ Fin 3 → ℝ)
    (b : ComponentIdx (S := realLorentzTensor 4) ![.up, .down]) :
    (Tensor.basis (S := realLorentzTensor 4) ![.up, .down]).repr
        (kkGaugeJacobianTensor dlam) b =
      kkGaugeJacobianComp dlam (b 0) (b 1) := by
  rw [← Tensor.componentMap_eq_repr, kkGaugeJacobianTensor,
    Tensor.componentMap_ofComponents]

/-- The gauge-shifted Kaluza–Klein configuration `A_μ ↦ A_μ + dlam_μ`. -/
def KaluzaKleinData.gaugeShift (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) : KaluzaKleinData :=
  { D with A := ⟨fun a => D.A a + dlam a⟩ }

/-- Components of the gauge-shifted potential are `A_μ + dlam_μ`. -/
@[simp] lemma KaluzaKleinData.gaugeShift_A (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) (a : Fin 1 ⊕ Fin 3) :
    (D.gaugeShift dlam).A a = D.A a + dlam a := rfl

/-- Pullback of the five-dimensional Kaluza–Klein metric by the tensor-valued compact-circle
shift Jacobian. -/
noncomputable def kkGaugePullbackMetric (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) : ℝT[4, .down, .down] :=
  kkMetricPullbackTensor (kkGaugeJacobianTensor dlam) (kkMetricTensor D)

/-- Component form of the five-dimensional diffeomorphism-to-`U(1)`-gauge theorem: the pullback
of `kkMetricTensor D` by `kkGaugeJacobianTensor dlam` at `(μ, ν)`. -/
private lemma kkGaugePullbackMetric_comp (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) (μ ν : Fin 1 ⊕ Fin 4) :
    (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr
        (kkGaugePullbackMetric D dlam) ![μ, ν] =
      kkMetricComp (D.gaugeShift dlam) μ ν := by
  simp only [kkGaugePullbackMetric, kkMetricPullbackTensor_basis_repr_apply,
    kkMetricTensor_basis_repr_apply, kkGaugeJacobianTensor_basis_repr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases μ with i | j
  · fin_cases i
    rcases ν with k | l
    · fin_cases k
      simp [kkGaugeJacobianComp, kkMetricComp, baseIndex, circleIndex,
        KaluzaKleinData.gaugeShift, Fintype.sum_sum_type, Fin.sum_univ_four]
      ring
    · fin_cases l <;>
        simp [kkGaugeJacobianComp, kkMetricComp, baseIndex, circleIndex,
          KaluzaKleinData.gaugeShift, Fintype.sum_sum_type, Fin.sum_univ_four] <;> ring
  · fin_cases j <;>
      (rcases ν with k | l
       · fin_cases k
         simp [kkGaugeJacobianComp, kkMetricComp, baseIndex, circleIndex,
           KaluzaKleinData.gaugeShift, Fintype.sum_sum_type, Fin.sum_univ_four]
         ring
       · fin_cases l <;>
           simp [kkGaugeJacobianComp, kkMetricComp, baseIndex, circleIndex,
             KaluzaKleinData.gaugeShift, Fintype.sum_sum_type, Fin.sum_univ_four] <;> ring)

/-- Tensor form of the five-dimensional diffeomorphism-to-`U(1)`-gauge theorem: pulling back
`kkMetricTensor D` by `kkGaugeJacobianTensor dlam` gives the metric of `D.gaugeShift dlam`. -/
lemma kkGaugeJacobianTensor_pullback (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) :
    kkGaugePullbackMetric D dlam = kkMetricTensor (D.gaugeShift dlam) := by
  apply (Tensor.basis (S := realLorentzTensor 4) ![.down, .down]).repr.injective
  ext b
  have hb : b = ![b 0, b 1] := by
    ext i; fin_cases i <;> rfl
  rw [hb, kkGaugePullbackMetric_comp D dlam (b 0) (b 1),
    kkMetricTensor_basis_repr_apply]
  simp

/-- Structure form of `kkGaugeJacobianTensor_pullback`, acting directly on a `KaluzaKleinData`. -/
lemma KaluzaKleinData.gaugeJacobianTensor_pullback (D : KaluzaKleinData)
    (dlam : Fin 1 ⊕ Fin 3 → ℝ) :
    kkGaugePullbackMetric D dlam = kkMetricTensor (D.gaugeShift dlam) :=
  kkGaugeJacobianTensor_pullback D dlam

/-!

## B. Maxwell field strength and gauge invariance

For a spacetime-dependent potential `A_μ(x)` the Maxwell field strength is
`F_{μν} = ∂_μ A_ν - ∂_ν A_μ`. Gauge transformations `A_μ ↦ A_μ + ∂_μ λ` leave `F_{μν}`
unchanged by Schwarz symmetry of the mixed partial derivatives `∂_μ ∂_ν λ = ∂_ν ∂_μ λ`.

-/

/-- Maxwell field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` of a spacetime-dependent vector potential
`A` at `x`. -/
noncomputable def maxwellFieldStrength (A : SpaceTime 3 → Lorentz.Vector 3)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ μ (fun y => A y ν) x - ∂_ ν (fun y => A y μ) x

/-- The Maxwell field strength is antisymmetric, `F_{μν} = -F_{νμ}`. -/
lemma maxwellFieldStrength_antisymm (A : SpaceTime 3 → Lorentz.Vector 3)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    maxwellFieldStrength A x μ ν = -maxwellFieldStrength A x ν μ := by
  simp only [maxwellFieldStrength]
  ring

/-- The diagonal components of the Maxwell field strength vanish. -/
lemma maxwellFieldStrength_diag (A : SpaceTime 3 → Lorentz.Vector 3)
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    maxwellFieldStrength A x μ μ = 0 := by
  simp [maxwellFieldStrength]

/-- Gauge-shifted vector potential `A_μ ↦ A_μ + ∂_μ λ` for a gauge parameter `λ` on spacetime. -/
noncomputable def gaugePotentialShift (A : SpaceTime 3 → Lorentz.Vector 3)
    (lam : SpaceTime 3 → ℝ) : SpaceTime 3 → Lorentz.Vector 3 :=
  fun y => ⟨fun a => A y a + ∂_ a lam y⟩

/-- Components of the gauge-shifted potential are `A_μ + ∂_μ λ`. -/
@[simp] lemma gaugePotentialShift_apply (A : SpaceTime 3 → Lorentz.Vector 3)
    (lam : SpaceTime 3 → ℝ) (y : SpaceTime 3) (a : Fin 1 ⊕ Fin 3) :
    gaugePotentialShift A lam y a = A y a + ∂_ a lam y := rfl

/-- Gauge invariance of the Maxwell field strength: shifting `A_μ` by `∂_ μ λ` leaves `F_{μν}`
unchanged for a twice differentiable gauge parameter `λ`. -/
lemma maxwellFieldStrength_gaugeShift (A : SpaceTime 3 → Lorentz.Vector 3)
    (lam : SpaceTime 3 → ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3)
    (hA : ∀ a, DifferentiableAt ℝ (fun y => A y a) x)
    (hlam : ContDiffAt ℝ 2 lam x) :
    maxwellFieldStrength (gaugePotentialShift A lam) x μ ν =
      maxwellFieldStrength A x μ ν := by
  simp only [maxwellFieldStrength, gaugePotentialShift_apply]
  have hμ : ∂_ μ (fun y => A y ν + ∂_ ν lam y) x =
      ∂_ μ (fun y => A y ν) x + ∂_ μ (∂_ ν lam) x :=
    SpaceTime.deriv_add_at μ (hA ν) (SpaceTime.deriv_differentiableAt ν hlam)
  have hν : ∂_ ν (fun y => A y μ + ∂_ μ lam y) x =
      ∂_ ν (fun y => A y μ) x + ∂_ ν (∂_ μ lam) x :=
    SpaceTime.deriv_add_at ν (hA μ) (SpaceTime.deriv_differentiableAt μ hlam)
  rw [hμ, hν, SpaceTime.deriv_comm_at μ ν hlam]
  ring

/-- The Maxwell field strength as a covariant real Lorentz tensor on `SpaceTime 3`. -/
noncomputable def maxwellFieldTensor (A : SpaceTime 3 → Lorentz.Vector 3)
    (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (maxwellFieldStrength A x)

/-- Components of the Maxwell field tensor are the field-strength components. -/
@[simp] lemma maxwellFieldTensor_components (A : SpaceTime 3 → Lorentz.Vector 3)
    (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (maxwellFieldTensor A x) b =
      maxwellFieldStrength A x (b 0) (b 1) := by
  simp [maxwellFieldTensor]

/-- Gauge invariance of the Maxwell field tensor under `A_μ ↦ A_μ + ∂_μ λ`. -/
lemma maxwellFieldTensor_gaugeShift (A : SpaceTime 3 → Lorentz.Vector 3)
    (lam : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hA : ∀ a, DifferentiableAt ℝ (fun y => A y a) x)
    (hlam : ContDiffAt ℝ 2 lam x) :
    maxwellFieldTensor (gaugePotentialShift A lam) x = maxwellFieldTensor A x := by
  apply (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr.injective
  ext b
  rw [maxwellFieldTensor_components, maxwellFieldTensor_components]
  exact maxwellFieldStrength_gaugeShift A lam x (b 0) (b 1) hA hlam

end GeneralRelativity.Modified.KaluzaKlein
