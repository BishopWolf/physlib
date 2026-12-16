/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.Basic
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.GaugeTransform
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.TriangularFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Five-dimensional curvature reduction, Maxwell stress-energy, and dilaton action

The Kaluza miracle `R^{(5)} = R^{(4)} - ¼ F_{ab} F^{ab}`, conformal tracelessness of
4D Maxwell stress-energy, equivalence between 5D vacuum and 4D Einstein–Maxwell equations, and
the dilaton-dependent reduced action density, on the upstream `CoordinateMetric 3` and covariant
real Lorentz tensors.

## i. Overview

At constant unit dilaton `φ = 1` on `D : KaluzaKleinData`, the horizontal Ricci tensor and
fifth-dimensional Ricci component combine to reduce the 5D scalar curvature `D.scalar5D` to the 4D
Einstein–Maxwell Lagrangian `R^{(4)} - ¼ F_{ab} F^{ab}`, and identify the horizontal 5D vacuum
Einstein equation with the 4D Einstein–Maxwell equations sourced by `maxwellStressEnergy`.

The reduction is carried out algebraically: the horizontal and fifth-dimensional Ricci components
`D.ricci5DHorizontal` and `D.ricci44` are defined directly by the stated component formulas rather
than derived from a five-dimensional coordinate curvature operator, so
`KaluzaKleinData.kaluza_miracle` certifies the agreement of the postulated components with the 4D
Einstein–Maxwell scalar. A potential-generated Maxwell field inherits gauge invariance in the
Maxwell invariant and stress-energy, and the trace of the 4D Einstein–Maxwell equation forces the
4D Ricci scalar to vanish while the 5D scalar curvature equals `-R^{(5)}_{44}`. For general dilaton
`φ` the reduced Einstein–Hilbert action density is `√(-G)(R^{(4)} - ¼ φ² F_{ab}F^{ab})`, which
splits into a gravity term scaling with `|φ|` and a Maxwell term scaling with `|φ|³`; the
unit-dilaton limit recovers the Kaluza miracle. Differentiating the reduced action density with
respect to a nonvanishing dilaton gives the algebraic dilaton field equation
`R^{(4)} = ¾ φ² F_{ab}F^{ab}`. Including spacetime variation of the dilaton, the gradient squared
`|∂φ|²` and the Einstein-frame dilaton kinetic term `(3/2) √(-det g) |∂φ|² / |φ|` are added to
the field-level reduced action; their gradient terms vanish for a constant dilaton and recover
the algebraic action density. Because the field-level action density is independent of the
compactification radius and even under negation of the dilaton field, it is invariant under the
T-duality involution at fixed four-dimensional fields, up to the dilaton gradient sign.

## ii. Key results

- `maxwellFieldInvariant`, `maxwellStressEnergy`, `maxwellStressEnergy_trace_zero` : 4D Maxwell
  invariant, stress-energy components, and tracelessness on `CoordinateMetric 3`.
- `maxwellStressEnergyTensor`, `maxwellStressEnergyTensor_basis_repr_apply`,
  `maxwellStressEnergyTensor_gaugeShift` : the Maxwell stress-energy as a covariant real Lorentz
  tensor and its gauge invariance.
- `KaluzaKleinData.ricci44`, `KaluzaKleinData.ricci5DHorizontal`,
  `KaluzaKleinData.ricci5DHorizontal_contraction`, `KaluzaKleinData.scalar4D`,
  `KaluzaKleinData.scalar5D`, `KaluzaKleinData.kaluza_miracle` : Kaluza miracle scalar
  reduction on `KaluzaKleinData`.
- `KaluzaKleinData.einstein4D_eq_zero_iff` : equivalence of 5D vacuum and 4D Einstein–Maxwell
  equations.
- `maxwellFieldInvariant_gaugeShift`, `maxwellStressEnergy_gaugeShift` : gauge invariance of the
  Maxwell invariant and stress-energy for a potential-generated field strength.
- `KaluzaKleinData.scalar4D_eq_zero_of_einstein4D`,
  `KaluzaKleinData.scalar5D_eq_neg_ricci44_of_einstein4D` : vanishing 4D Ricci scalar and the 5D
  curvature identity `R^{(5)} = -R^{(5)}_{44}` from the 4D vacuum equations.
- `KaluzaKleinData.dilatonScalar5D`, `KaluzaKleinData.reducedActionDensity`,
  `KaluzaKleinData.reducedGravityTerm`, `KaluzaKleinData.reducedMaxwellTerm` : dilaton-dependent
  reduced action density and its gravity and Maxwell parts.
- `KaluzaKleinData.reducedGravityTerm_eq_abs_mul_sqrt`,
  `KaluzaKleinData.reducedMaxwellTerm_eq_abs_cube_mul_sqrt` : the `|φ|` and `|φ|³` dilaton
  scalings of the reduced action terms.
- `KaluzaKleinData.reducedActionDensity_unitDilaton` : agreement with the unit-dilaton
  Kaluza miracle.
- `KaluzaKleinData.dilatonActionDensityAt`,
  `KaluzaKleinData.reducedActionDensity_eq_dilatonActionDensityAt` : reduced action density as
  a function of a variable dilaton.
- `KaluzaKleinData.hasDerivAt_dilatonActionDensityAt_pos`,
  `KaluzaKleinData.hasDerivAt_dilatonActionDensityAt_neg` : dilaton derivative of the reduced
  action density.
- `KaluzaKleinData.dilatonFieldEquation`,
  `KaluzaKleinData.dilatonFieldEquation_iff_deriv_eq_zero` : algebraic dilaton field equation
  and its equivalence to stationarity of the reduced action density.
- `dilatonGradientSq`, `dilatonGradientSq_const` : squared gradient `|∂φ|²` of a varying
  dilaton field and its vanishing for constant fields.
- `einsteinFrameDilatonKineticTerm`, `einsteinFrameMaxwellTerm`,
  `einsteinFrameGravityTerm` : Einstein-frame reduced action terms with dilaton gradients.
- `einsteinFrameActionDensity`,
  `KaluzaKleinData.einsteinFrameActionDensity_const` : full Einstein-frame action density and
  its constant-dilaton limit.
- `dilatonGradientSq_neg` : negating the dilaton flips each gradient component while leaving
  the squared gradient unchanged.
- `einsteinFrameActionDensity_negDilaton` : invariance of the field-level action density under
  dilaton negation, the gradient-sign part of T-duality invariance.

## iii. Table of contents

- A. Five-dimensional curvature reduction and Maxwell stress-energy
- B. Gauge invariance and traced vacuum equations
- C. Dilaton-dependent reduced action
- D. Dilaton field equation
- E. Dilaton kinetic and gradient terms
- F. T-duality invariance of the action density

## iv. References

* Theodor Kaluza, *Zum Unitätsproblem der Physik*, *Sitzungsberichte der Preußischen Akademie der
  Wissenschaften zu Berlin, Mathematisch-Physikalische Klasse* (1921), pp. 966-972.
  [ref: Kaluza1921]
* Oskar Klein, *Quantentheorie und fünfdimensionale Relativitätstheorie*, *Zeitschrift für Physik*
  37, pp. 895-906 (1926), Sec. 1-2. [ref: Klein1926]
* Oskar Klein, *The Atomicity of Electricity as a Quantum Theory Law*, *Nature* 118, p. 516 (1926).
  [ref: Klein1926Nature]
* J. M. Overduin and P. S. Wesson, *Kaluza-Klein Gravity*, *Physics Reports* 283, pp. 303-380
  (1997), Sec. 2 (https://arxiv.org/pdf/gr-qc/9805018#page=9). [ref: OverduinWesson1997]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace KaluzaKlein

open CoordinateMetric TensorSpecies Tensor
open scoped SpaceTime realLorentzTensor

/-!

## A. Five-dimensional curvature reduction and Maxwell stress-energy

On `KaluzaKleinData` the horizontal and fifth-dimensional Ricci components combine into the
4D Einstein–Maxwell Lagrangian, with traceless Maxwell stress-energy.

-/

/-- 4D Maxwell field invariant `F_{μν} F^{μν} = g^{μa} g^{νb} F_{μν} F_{ab}`. -/
noncomputable def maxwellFieldInvariant (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down]) : ℝ :=
  ∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
    ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b * D.M.ginvComp D.x c d *
        (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d]

/-- 4D Maxwell stress-energy tensor `T_{μν} = F_{μρ} F_ν^ρ - ¼ g_{μν} F_{ρσ} F^{ρσ}`. -/
noncomputable def maxwellStressEnergy (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down]) (a b : Fin 1 ⊕ Fin 3) : ℝ :=
  (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d])
    - (1 / 4) * D.M.gComp D.x a b * maxwellFieldInvariant D F

/-- 4D Maxwell stress-energy as a covariant `(0, 2)` real Lorentz tensor. -/
noncomputable def maxwellStressEnergyTensor (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down]) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (maxwellStressEnergy D F)

/-- Standard-basis components of `maxwellStressEnergyTensor` are `maxwellStressEnergy`. -/
@[simp] lemma maxwellStressEnergyTensor_basis_repr_apply (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down])
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis _).repr (maxwellStressEnergyTensor D F) b =
      maxwellStressEnergy D F (b 0) (b 1) := by
  simp [maxwellStressEnergyTensor]

/-- The metric contraction of the quadratic Maxwell form equals the Maxwell invariant. -/
lemma maxwellQuadratic_trace (D : KaluzaKleinData) (F : ℝT[3, .down, .down]) :
    (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] *
            (Tensor.basis _).repr F ![b, d])) =
      maxwellFieldInvariant D F := by
  simp only [maxwellFieldInvariant]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Contraction of the quadratic Maxwell field combination against the inverse metric gives half
the Maxwell invariant. -/
lemma maxwellFieldContraction_eq (D : KaluzaKleinData) (F : ℝT[3, .down, .down]) :
    (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        ((1 / 2) * ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] *
            (Tensor.basis _).repr F ![b, d])) =
      (1 / 2) * maxwellFieldInvariant D F := by
  calc (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
        D.M.ginvComp D.x a b *
          ((1 / 2) * ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
            D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] *
              (Tensor.basis _).repr F ![b, d]))
      = (1 / 2) * (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
        D.M.ginvComp D.x a b *
          (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
            D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] *
              (Tensor.basis _).repr F ![b, d])) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = (1 / 2) * maxwellFieldInvariant D F := by rw [maxwellQuadratic_trace]

/-- The 4D Maxwell stress-energy tensor is traceless in four spacetime dimensions. -/
lemma maxwellStressEnergy_trace_zero (D : KaluzaKleinData) (F : ℝT[3, .down, .down])
    (hx : D.x ∈ D.M.domain) :
    (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b * maxwellStressEnergy D F a b) = 0 := by
  simp only [maxwellStressEnergy, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] *
            (Tensor.basis _).repr F ![b, d])) =
      maxwellFieldInvariant D F :=
    maxwellQuadratic_trace D F
  have h2 : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        ((1 / 4) * D.M.gComp D.x a b * maxwellFieldInvariant D F)) =
      maxwellFieldInvariant D F := by
    have htr := D.M.sum_ginvComp_mul_gComp hx
    calc (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x a b *
            ((1 / 4) * D.M.gComp D.x a b * maxwellFieldInvariant D F))
        = ∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
            ((1 / 4) * maxwellFieldInvariant D F) *
              (D.M.ginvComp D.x a b * D.M.gComp D.x a b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = ((1 / 4) * maxwellFieldInvariant D F) *
            (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
              D.M.ginvComp D.x a b * D.M.gComp D.x a b) := by
          simp_rw [← Finset.mul_sum]
      _ = maxwellFieldInvariant D F := by
          rw [htr]
          ring
  rw [h1, h2, sub_self]

/-- Fifth-dimension `(4, 4)` Kaluza–Klein Ricci component `R^{(5)}_{44} = ¼ F_{ab} F^{ab}` in
the constant unit-dilaton (`φ = 1`) compactification. -/
noncomputable def KaluzaKleinData.ricci44 (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down]) : ℝ :=
  (1 / 4) * maxwellFieldInvariant D F

/-- Four-dimensional Ricci scalar `R^{(4)} = g^{ab} R^{(4)}_{ab}` of the base metric. -/
noncomputable def KaluzaKleinData.scalar4D (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) : ℝ :=
  ∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
    D.M.ginvComp D.x a b * (Tensor.basis _).repr R4 ![a, b]

/-- Horizontal four-dimensional Kaluza–Klein Ricci tensor
`R^{(5)}_{ab} = R^{(4)}_{ab} - ½ g^{cd} F_{ac} F_{bd}` in the unit-dilaton (`φ = 1`)
compactification. -/
noncomputable def KaluzaKleinData.ricci5DHorizontal (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down])
    (a b : Fin 1 ⊕ Fin 3) : ℝ :=
  (Tensor.basis _).repr R4 ![a, b] - (1 / 2) *
    ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d]

/-- Five-dimensional Kaluza–Klein scalar curvature
`R^{(5)} = g^{ab} R^{(5)}_{ab} + R^{(5)}_{44}` in the unit-dilaton (`φ = 1`)
compactification. -/
noncomputable def KaluzaKleinData.scalar5D (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) : ℝ :=
  (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
    D.M.ginvComp D.x a b * D.ricci5DHorizontal R4 F a b) + D.ricci44 F

/-- The Kaluza miracle: the 5D Einstein–Hilbert scalar curvature `R^{(5)}` reduces identically to
the 4D Einstein–Maxwell Lagrangian `R^{(4)} - ¼ F_{ab} F^{ab}`. -/
lemma KaluzaKleinData.kaluza_miracle (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) :
    D.scalar5D R4 F =
      D.scalar4D R4 - (1 / 4) * maxwellFieldInvariant D F := by
  simp only [KaluzaKleinData.scalar5D, KaluzaKleinData.scalar4D,
    KaluzaKleinData.ricci5DHorizontal, KaluzaKleinData.ricci44, mul_sub,
    Finset.sum_sub_distrib]
  rw [maxwellFieldContraction_eq]
  ring

/-- Contracting the horizontal 5D Ricci tensor with the inverse base metric gives
`R^{(4)} - ½ F_{ab} F^{ab}`. -/
lemma KaluzaKleinData.ricci5DHorizontal_contraction (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) :
    (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b * D.ricci5DHorizontal R4 F a b) =
      D.scalar4D R4 - (1 / 2) * maxwellFieldInvariant D F := by
  calc (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
        D.M.ginvComp D.x a b * D.ricci5DHorizontal R4 F a b)
      = (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x a b * (Tensor.basis _).repr R4 ![a, b]) -
          (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
            D.M.ginvComp D.x a b *
              ((1 / 2) * ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
                D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] *
                  (Tensor.basis _).repr F ![b, d])) := by
        simp only [KaluzaKleinData.ricci5DHorizontal, mul_sub, Finset.sum_sub_distrib]
    _ = D.scalar4D R4 - (1 / 2) * maxwellFieldInvariant D F := by
        rw [maxwellFieldContraction_eq]
        rfl

/-- Vanishing of the 5D horizontal Kaluza–Klein Einstein tensor `G^{(5)}_{ab} = R^{(5)}_{ab} -
½ g_{ab} R^{(5)} = 0` is equivalent to the 4D Einstein–Maxwell equation
`G^{(4)}_{ab} = ½ T^{EM}_{ab}`. -/
lemma KaluzaKleinData.einstein4D_eq_zero_iff (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down])
    (a b : Fin 1 ⊕ Fin 3) :
    D.ricci5DHorizontal R4 F a b -
        (1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F = 0 ↔
      (Tensor.basis _).repr R4 ![a, b] -
          (1 / 2) * D.M.gComp D.x a b * D.scalar4D R4 =
        (1 / 2) * maxwellStressEnergy D F a b := by
  rw [D.kaluza_miracle]
  simp only [KaluzaKleinData.ricci5DHorizontal, KaluzaKleinData.scalar4D,
    maxwellStressEnergy]
  constructor <;> intro h <;> linarith

/-!

## B. Gauge invariance and traced vacuum equations

A potential-generated Maxwell field inherits the gauge invariance of its field strength in the
Maxwell invariant and stress-energy, while the trace of the 4D Einstein–Maxwell equation forces
the 4D Ricci scalar to vanish and identifies the 5D scalar curvature with `-R^{(5)}_{44}`.

-/

/-- Gauge invariance of the Maxwell invariant for a potential-generated field strength. -/
lemma maxwellFieldInvariant_gaugeShift (D : KaluzaKleinData)
    (A : SpaceTime 3 → Lorentz.Vector 3) (lam : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hA : ∀ a, DifferentiableAt ℝ (fun y => A y a) x)
    (hlam : ContDiffAt ℝ 2 lam x) :
    maxwellFieldInvariant D (maxwellFieldTensor (gaugePotentialShift A lam) x) =
      maxwellFieldInvariant D (maxwellFieldTensor A x) := by
  rw [maxwellFieldTensor_gaugeShift A lam x hA hlam]

/-- Gauge invariance of the Maxwell stress-energy for a potential-generated field strength. -/
lemma maxwellStressEnergy_gaugeShift (D : KaluzaKleinData)
    (A : SpaceTime 3 → Lorentz.Vector 3) (lam : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hA : ∀ a, DifferentiableAt ℝ (fun y => A y a) x)
    (hlam : ContDiffAt ℝ 2 lam x) (a b : Fin 1 ⊕ Fin 3) :
    maxwellStressEnergy D (maxwellFieldTensor (gaugePotentialShift A lam) x) a b =
      maxwellStressEnergy D (maxwellFieldTensor A x) a b := by
  rw [maxwellFieldTensor_gaugeShift A lam x hA hlam]

/-- Gauge invariance of the tensor-valued Maxwell stress-energy for a potential-generated field
strength. -/
lemma maxwellStressEnergyTensor_gaugeShift (D : KaluzaKleinData)
    (A : SpaceTime 3 → Lorentz.Vector 3) (lam : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hA : ∀ a, DifferentiableAt ℝ (fun y => A y a) x)
    (hlam : ContDiffAt ℝ 2 lam x) :
    maxwellStressEnergyTensor D (maxwellFieldTensor (gaugePotentialShift A lam) x) =
      maxwellStressEnergyTensor D (maxwellFieldTensor A x) := by
  unfold maxwellStressEnergyTensor
  rw [maxwellFieldTensor_gaugeShift A lam x hA hlam]

/-- The trace of the horizontal 5D vacuum Einstein equation forces the 4D Ricci scalar to vanish. -/
lemma KaluzaKleinData.scalar4D_eq_zero_of_einstein4D (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down])
    (hx : D.x ∈ D.M.domain)
    (h : ∀ a b : Fin 1 ⊕ Fin 3,
      D.ricci5DHorizontal R4 F a b -
        (1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F = 0) :
    D.scalar4D R4 = 0 := by
  have hcontr : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        (D.ricci5DHorizontal R4 F a b -
          (1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [h a b, mul_zero]
  have htrace : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        ((1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F)) =
      2 * D.scalar5D R4 F := by
    calc (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x a b *
            ((1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F))
        = (1 / 2 * D.scalar5D R4 F) *
            (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
              D.M.ginvComp D.x a b * D.M.gComp D.x a b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = 2 * D.scalar5D R4 F := by
          rw [D.M.sum_ginvComp_mul_gComp hx]
          ring
  have hL : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        (D.ricci5DHorizontal R4 F a b -
          (1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F)) =
      D.scalar4D R4 - (1 / 2) * maxwellFieldInvariant D F -
        2 * D.scalar5D R4 F := by
    calc (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x a b *
            (D.ricci5DHorizontal R4 F a b -
              (1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F))
        = (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
            D.M.ginvComp D.x a b * D.ricci5DHorizontal R4 F a b) -
            (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
              D.M.ginvComp D.x a b *
                ((1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F)) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
      _ = (D.scalar4D R4 - (1 / 2) * maxwellFieldInvariant D F) -
            2 * D.scalar5D R4 F := by
          rw [D.ricci5DHorizontal_contraction, htrace]
  rw [hL] at hcontr
  rw [D.kaluza_miracle] at hcontr
  linarith

/-- Under the horizontal 5D vacuum Einstein equation the 5D scalar curvature equals minus the
fifth-dimensional Ricci component, `R^{(5)} = -R^{(5)}_{44}`. -/
lemma KaluzaKleinData.scalar5D_eq_neg_ricci44_of_einstein4D (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down])
    (hx : D.x ∈ D.M.domain)
    (h : ∀ a b : Fin 1 ⊕ Fin 3,
      D.ricci5DHorizontal R4 F a b -
        (1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F = 0) :
    D.scalar5D R4 F = -D.ricci44 F := by
  have h0 := D.scalar4D_eq_zero_of_einstein4D R4 F hx h
  rw [D.kaluza_miracle, h0]
  simp only [KaluzaKleinData.ricci44]
  ring

/-!

## C. Dilaton-dependent reduced action

For general dilaton `φ`, the five-dimensional volume density gives `√(-G) = |φ| √(-det g)` and the
horizontal Maxwell kinetic term acquires a `φ²` factor, so the reduced Einstein–Hilbert action
density is `|φ| √(-det g) (R^{(4)} - ¼ φ² F_{ab}F^{ab})`. The gravity term scales linearly with
`|φ|` while the Maxwell term scales with `|φ|³`. This is the algebraic reduction at fixed
base data, up to total derivatives of dilaton gradients in a general varying-dilaton background.

-/

/-- Dilaton-rescaled five-dimensional scalar curvature
`R^{(5)} = R^{(4)} - ¼ φ² F_{ab}F^{ab}` entering the reduced Einstein–Hilbert action density. -/
noncomputable def KaluzaKleinData.dilatonScalar5D (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) : ℝ :=
  D.scalar4D R4 - (1 / 4) * D.φ ^ 2 * maxwellFieldInvariant D F

/-- Dilaton-dependent gravity term `√(-G) R^{(4)}` of the reduced action density. -/
noncomputable def KaluzaKleinData.reducedGravityTerm (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) : ℝ :=
  kkVolumeDensity D * D.scalar4D R4

/-- Dilaton-dependent Maxwell term `¼ φ² √(-G) F_{ab}F^{ab}` of the reduced action density. -/
noncomputable def KaluzaKleinData.reducedMaxwellTerm (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down]) : ℝ :=
  (1 / 4) * D.φ ^ 2 * kkVolumeDensity D * maxwellFieldInvariant D F

/-- Dilaton-dependent reduced five-dimensional Einstein–Hilbert action density
`√(-G) (R^{(4)} - ¼ φ² F_{ab}F^{ab})`. -/
noncomputable def KaluzaKleinData.reducedActionDensity (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) : ℝ :=
  kkVolumeDensity D * D.dilatonScalar5D R4 F

/-- The gravity term of the reduced action density is
`|φ| √(-det g) R^{(4)}`. -/
lemma KaluzaKleinData.reducedGravityTerm_eq_abs_mul_sqrt (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) :
    D.reducedGravityTerm R4 = |D.φ| * Real.sqrt (-(D.M.gMatrix D.x).det) * D.scalar4D R4 := by
  unfold KaluzaKleinData.reducedGravityTerm
  rw [kkVolumeDensity_eq_abs_mul_sqrt]

/-- The Maxwell term of the reduced action density is
`¼ |φ|³ √(-det g) F_{ab}F^{ab}`. -/
lemma KaluzaKleinData.reducedMaxwellTerm_eq_abs_cube_mul_sqrt (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down]) :
    D.reducedMaxwellTerm F =
      (1 / 4) * |D.φ| ^ 3 * Real.sqrt (-(D.M.gMatrix D.x).det) * maxwellFieldInvariant D F := by
  unfold KaluzaKleinData.reducedMaxwellTerm
  rw [kkVolumeDensity_eq_abs_mul_sqrt]
  have h3 : |D.φ| ^ 3 = D.φ ^ 2 * |D.φ| := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, sq_abs]
  calc (1 / 4) * D.φ ^ 2 * (|D.φ| * Real.sqrt (-(D.M.gMatrix D.x).det)) *
        maxwellFieldInvariant D F
      = (1 / 4) * (D.φ ^ 2 * |D.φ|) * Real.sqrt (-(D.M.gMatrix D.x).det) *
          maxwellFieldInvariant D F := by ring
    _ = (1 / 4) * |D.φ| ^ 3 * Real.sqrt (-(D.M.gMatrix D.x).det) *
          maxwellFieldInvariant D F := by rw [← h3]

/-- The reduced action density is the gravity term minus the Maxwell term. -/
lemma KaluzaKleinData.reducedActionDensity_eq_gravity_sub_maxwell (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) :
    D.reducedActionDensity R4 F = D.reducedGravityTerm R4 - D.reducedMaxwellTerm F := by
  unfold KaluzaKleinData.reducedActionDensity KaluzaKleinData.reducedGravityTerm
    KaluzaKleinData.reducedMaxwellTerm KaluzaKleinData.dilatonScalar5D
  ring

/-- The reduced action density in terms of the base determinant and dilaton:
`|φ| √(-det g) (R^{(4)} - ¼ φ² F_{ab}F^{ab})`. -/
lemma KaluzaKleinData.reducedActionDensity_eq_abs_mul_sqrt (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) :
    D.reducedActionDensity R4 F = |D.φ| * Real.sqrt (-(D.M.gMatrix D.x).det) *
      (D.scalar4D R4 - (1 / 4) * D.φ ^ 2 * maxwellFieldInvariant D F) := by
  unfold KaluzaKleinData.reducedActionDensity KaluzaKleinData.dilatonScalar5D
  rw [kkVolumeDensity_eq_abs_mul_sqrt]

/-- At unit dilaton the dilaton-rescaled scalar curvature agrees with the Kaluza miracle scalar
`D.scalar5D`. -/
lemma KaluzaKleinData.dilatonScalar5D_unitDilaton (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) (hφ : D.φ = 1) :
    D.dilatonScalar5D R4 F = D.scalar5D R4 F := by
  rw [D.kaluza_miracle]
  unfold KaluzaKleinData.dilatonScalar5D
  rw [hφ]
  norm_num

/-- At unit dilaton the reduced action density is `√(-det g)` times the Kaluza miracle scalar
curvature. -/
lemma KaluzaKleinData.reducedActionDensity_unitDilaton (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) (hφ : D.φ = 1) :
    D.reducedActionDensity R4 F =
      Real.sqrt (-(D.M.gMatrix D.x).det) * D.scalar5D R4 F := by
  unfold KaluzaKleinData.reducedActionDensity
  rw [D.dilatonScalar5D_unitDilaton R4 F hφ, kkVolumeDensity_eq_abs_mul_sqrt, hφ]
  norm_num

/-!

## D. Dilaton field equation

Varying the reduced action density with respect to the dilaton at fixed base metric and Maxwell
field gives the algebraic dilaton field equation `R^{(4)} = ¾ φ² F_{ab}F^{ab}`. This is the
stationarity condition for the algebraic density above; derivative terms of a spacetime-varying
dilaton are not included.

-/

/-- Reduced action density as a function of a varying dilaton `φ`,
`|φ| √(-det g) (R^{(4)} - ¼ φ² F_{ab}F^{ab})`. -/
noncomputable def KaluzaKleinData.dilatonActionDensityAt (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) (φ : ℝ) : ℝ :=
  |φ| * Real.sqrt (-(D.M.gMatrix D.x).det) *
    (D.scalar4D R4 - (1 / 4) * φ ^ 2 * maxwellFieldInvariant D F)

/-- At the configuration dilaton the variable-dilaton action density equals
`reducedActionDensity`. -/
lemma KaluzaKleinData.reducedActionDensity_eq_dilatonActionDensityAt (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) :
    D.reducedActionDensity R4 F = D.dilatonActionDensityAt R4 F D.φ := by
  unfold KaluzaKleinData.reducedActionDensity KaluzaKleinData.dilatonScalar5D
    KaluzaKleinData.dilatonActionDensityAt
  rw [kkVolumeDensity_eq_abs_mul_sqrt]

/-- Derivative of the dilaton quadratic factor `R^{(4)} - ¼ φ² F_{ab}F^{ab}`. -/
private lemma hasDerivAt_dilaton_quadratic (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) (φ : ℝ) :
    HasDerivAt
      (fun x : ℝ => D.scalar4D R4 - (1 / 4) * x ^ 2 * maxwellFieldInvariant D F)
      (-((1 / 4) * (2 * φ) * maxwellFieldInvariant D F)) φ := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * φ) φ := by
    simpa using hasDerivAt_pow 2 φ
  have hmul : HasDerivAt
      (fun x : ℝ => (1 / 4) * x ^ 2 * maxwellFieldInvariant D F)
      ((1 / 4) * (2 * φ) * maxwellFieldInvariant D F) φ :=
    (hpow.const_mul (1 / 4)).mul_const (maxwellFieldInvariant D F)
  exact hmul.const_sub (D.scalar4D R4)

/-- Derivative of the reduced action density with respect to a positive dilaton:
`∂_φ (|φ| √(-det g)(R^{(4)} - ¼ φ² F²)) = √(-det g)(R^{(4)} - ¾ φ² F²)`. -/
lemma KaluzaKleinData.hasDerivAt_dilatonActionDensityAt_pos (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) {φ : ℝ} (hφ : 0 < φ) :
    HasDerivAt (D.dilatonActionDensityAt R4 F)
      (Real.sqrt (-(D.M.gMatrix D.x).det) *
        (D.scalar4D R4 - (3 / 4) * φ ^ 2 * maxwellFieldInvariant D F)) φ := by
  have hderiv := ((hasDerivAt_abs_pos hφ).mul_const
      (Real.sqrt (-(D.M.gMatrix D.x).det))).mul
    (hasDerivAt_dilaton_quadratic D R4 F φ)
  convert hderiv using 1
  · funext x
    simp [KaluzaKleinData.dilatonActionDensityAt, Pi.mul_apply]
  · rw [abs_of_pos hφ]
    ring

/-- Derivative of the reduced action density with respect to a negative dilaton:
`∂_φ (|φ| √(-det g)(R^{(4)} - ¼ φ² F²)) = -√(-det g)(R^{(4)} - ¾ φ² F²)`. -/
lemma KaluzaKleinData.hasDerivAt_dilatonActionDensityAt_neg (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) {φ : ℝ} (hφ : φ < 0) :
    HasDerivAt (D.dilatonActionDensityAt R4 F)
      (-(Real.sqrt (-(D.M.gMatrix D.x).det) *
        (D.scalar4D R4 - (3 / 4) * φ ^ 2 * maxwellFieldInvariant D F))) φ := by
  have hderiv := ((hasDerivAt_abs_neg hφ).mul_const
      (Real.sqrt (-(D.M.gMatrix D.x).det))).mul
    (hasDerivAt_dilaton_quadratic D R4 F φ)
  convert hderiv using 1
  · funext x
    simp [KaluzaKleinData.dilatonActionDensityAt, Pi.mul_apply]
  · rw [abs_of_neg hφ]
    ring

/-- Algebraic dilaton field equation `R^{(4)} - ¾ φ² F_{ab}F^{ab} = 0` obtained from stationarity
of the reduced action density with respect to a nonvanishing dilaton. -/
def KaluzaKleinData.dilatonFieldEquation (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) : Prop :=
  D.scalar4D R4 - (3 / 4) * D.φ ^ 2 * maxwellFieldInvariant D F = 0

/-- The dilaton field equation is equivalent to stationarity of the reduced action density with
respect to the configuration dilaton for a regular Lorentzian base metric. -/
lemma KaluzaKleinData.dilatonFieldEquation_iff_deriv_eq_zero (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down])
    (hφ : D.φ ≠ 0) (hdet : (D.M.gMatrix D.x).det < 0) :
    D.dilatonFieldEquation R4 F ↔ deriv (D.dilatonActionDensityAt R4 F) D.φ = 0 := by
  have hS : Real.sqrt (-(D.M.gMatrix D.x).det) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  unfold KaluzaKleinData.dilatonFieldEquation
  rcases hφ.lt_or_gt with hneg | hpos
  · rw [(D.hasDerivAt_dilatonActionDensityAt_neg R4 F hneg).deriv]
    rw [neg_eq_zero, mul_eq_zero]
    simp [hS]
  · rw [(D.hasDerivAt_dilatonActionDensityAt_pos R4 F hpos).deriv]
    rw [mul_eq_zero]
    simp [hS]

/-!

## E. Dilaton kinetic and gradient terms

For a varying dilaton field `φ` the gradient squared is
`|∂φ|² = g^{μν} ∂_μ φ ∂_ν φ`. In the Einstein-frame conformal metric `g_E = |φ| g` the reduced
action density acquires the dilaton kinetic term `-(3/2) √(-det g_E) |∂φ|²_E / φ²`, which in
base-metric variables is `-(3/2) √(-det g) |∂φ|² / |φ|`. Together with the Einstein-frame gravity
and Maxwell terms this gives the field-level action density
`√(-det g)(|φ| R_E - (3/2) |∂φ|² / |φ| - ¼ |φ|³ F_{μν}F^{μν})`, where `R_E` is contracted with
the base inverse metric. For a constant dilaton the gradient term vanishes and the algebraic
`reducedActionDensity` is recovered.

-/

/-- Four-dimensional Ricci scalar `R = g^{ab} R_{ab}` with respect to an arbitrary coordinate
metric `M` at `x`. -/
noncomputable def scalar4DAt (M : CoordinateMetric 3) (x : SpaceTime 3)
    (R4 : ℝT[3, .down, .down]) : ℝ :=
  ∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
    M.ginvComp x a b * (Tensor.basis _).repr R4 ![a, b]

/-- The base Ricci scalar of a `KaluzaKleinData` is the coordinate-metric contraction at its base
point. -/
@[simp] lemma KaluzaKleinData.scalar4D_eq_at (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) :
    D.scalar4D R4 = scalar4DAt D.M D.x R4 := rfl

/-- 4D Maxwell field invariant `F_{μν} F^{μν} = g^{μa} g^{νb} F_{μν} F_{ab}` with respect to an
arbitrary coordinate metric `M` at `x`. -/
noncomputable def maxwellFieldInvariantAt (M : CoordinateMetric 3) (x : SpaceTime 3)
    (F : ℝT[3, .down, .down]) : ℝ :=
  ∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
    ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
      M.ginvComp x a b * M.ginvComp x c d *
        (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d]

/-- The Maxwell invariant of a `KaluzaKleinData` is the coordinate-metric contraction at its base
point. -/
@[simp] lemma maxwellFieldInvariant_eq_at (D : KaluzaKleinData)
    (F : ℝT[3, .down, .down]) :
    maxwellFieldInvariant D F = maxwellFieldInvariantAt D.M D.x F := rfl

/-- Squared gradient `|∂φ|² = g^{μν} ∂_μ φ ∂_ν φ` of a scalar dilaton field with respect to a
coordinate metric `M` at `x`. -/
noncomputable def dilatonGradientSq (M : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    M.ginvComp x μ ν * (∂_ μ φ x) * (∂_ ν φ x)

/-- A constant dilaton field has zero squared gradient. -/
@[simp] lemma dilatonGradientSq_const (M : CoordinateMetric 3) (φ₀ : ℝ) (x : SpaceTime 3) :
    dilatonGradientSq M (fun _ => φ₀) x = 0 := by
  simp [dilatonGradientSq, SpaceTime.deriv_const_at]

/-- Einstein-frame gravity term `|φ| √(-det g) R_E` written with the base inverse metric, where
`R_E` is the Einstein-frame Ricci tensor. -/
noncomputable def einsteinFrameGravityTerm (M : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (R4 : ℝT[3, .down, .down]) : ℝ :=
  |φ x| * Real.sqrt (-(M.gMatrix x).det) * scalar4DAt M x R4

/-- Einstein-frame dilaton kinetic term `(3/2) √(-det g) |∂φ|² / |φ|` in base-metric
variables. -/
noncomputable def einsteinFrameDilatonKineticTerm (M : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  (3 / 2) * Real.sqrt (-(M.gMatrix x).det) * dilatonGradientSq M φ x / |φ x|

/-- Einstein-frame Maxwell term `¼ |φ|³ √(-det g) F_{μν}F^{μν}` in base-metric variables. -/
noncomputable def einsteinFrameMaxwellTerm (M : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (F : ℝT[3, .down, .down]) : ℝ :=
  (1 / 4) * |φ x| ^ 3 * Real.sqrt (-(M.gMatrix x).det) * maxwellFieldInvariantAt M x F

/-- Einstein-frame reduced action density including the dilaton kinetic and gradient terms:
`√(-det g)(|φ| R_E - (3/2) |∂φ|² / |φ| - ¼ |φ|³ F_{μν}F^{μν})`. -/
noncomputable def einsteinFrameActionDensity (M : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) : ℝ :=
  einsteinFrameGravityTerm M φ x R4 - einsteinFrameDilatonKineticTerm M φ x
    - einsteinFrameMaxwellTerm M φ x F

/-- The Einstein-frame action density is the gravity term minus the kinetic and Maxwell terms. -/
lemma einsteinFrameActionDensity_eq_gravity_sub_kinetic_sub_maxwell (M : CoordinateMetric 3)
    (φ : SpaceTime 3 → ℝ) (x : SpaceTime 3) (R4 : ℝT[3, .down, .down])
    (F : ℝT[3, .down, .down]) :
    einsteinFrameActionDensity M φ x R4 F =
      einsteinFrameGravityTerm M φ x R4 - einsteinFrameDilatonKineticTerm M φ x
        - einsteinFrameMaxwellTerm M φ x F := rfl

/-- A constant dilaton has zero Einstein-frame dilaton kinetic term. -/
@[simp] lemma einsteinFrameDilatonKineticTerm_const (M : CoordinateMetric 3) (φ₀ : ℝ)
    (x : SpaceTime 3) :
    einsteinFrameDilatonKineticTerm M (fun _ => φ₀) x = 0 := by
  simp [einsteinFrameDilatonKineticTerm]

/-- At constant dilaton the Einstein-frame action density reduces to the algebraic
`reducedActionDensity`. -/
lemma KaluzaKleinData.einsteinFrameActionDensity_const (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) :
    einsteinFrameActionDensity D.M (fun _ => D.φ) D.x R4 F =
      D.reducedActionDensity R4 F := by
  rw [D.reducedActionDensity_eq_gravity_sub_maxwell, D.reducedGravityTerm_eq_abs_mul_sqrt,
    D.reducedMaxwellTerm_eq_abs_cube_mul_sqrt]
  simp only [einsteinFrameActionDensity, einsteinFrameGravityTerm,
    einsteinFrameDilatonKineticTerm, einsteinFrameMaxwellTerm, dilatonGradientSq_const,
    KaluzaKleinData.scalar4D_eq_at, maxwellFieldInvariant_eq_at]
  ring

/-!

## F. T-duality invariance of the action density

T-duality of the compactification circle at fixed dilaton replaces the proper radius by its
reciprocal while leaving the four-dimensional base metric, dilaton profile, and Maxwell field
untransformed. The field-level Einstein-frame action density does not depend on the circle
radius, so it is unchanged by T-duality. It is also even in the dilaton field: negating the
dilaton reverses every component of its gradient, while the squared gradient and the absolute
dilaton factors in the action density are unchanged.

-/

/-- Squared dilaton gradient is unchanged when the dilaton field is negated; each component of
the gradient changes sign. -/
lemma dilatonGradientSq_neg (M : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) :
    dilatonGradientSq M (fun y => -φ y) x = dilatonGradientSq M φ x := by
  unfold dilatonGradientSq
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [SpaceTime.deriv_neg_at, SpaceTime.deriv_neg_at]
  ring

/-- The field-level Einstein-frame action density is invariant under negation of the dilaton
field. -/
lemma einsteinFrameActionDensity_negDilaton (M : CoordinateMetric 3)
    (φ : SpaceTime 3 → ℝ) (x : SpaceTime 3) (R4 F : ℝT[3, .down, .down]) :
    einsteinFrameActionDensity M (fun y => -φ y) x R4 F =
      einsteinFrameActionDensity M φ x R4 F := by
  unfold einsteinFrameActionDensity einsteinFrameGravityTerm
    einsteinFrameDilatonKineticTerm einsteinFrameMaxwellTerm
  rw [dilatonGradientSq_neg]
  simp

end KaluzaKlein

end Modified

end GeneralRelativity
