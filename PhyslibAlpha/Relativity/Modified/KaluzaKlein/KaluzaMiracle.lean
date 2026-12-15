/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.Modified.KaluzaKlein.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Five-dimensional curvature reduction and Maxwell stress-energy

The Kaluza miracle `R^{(5)} = R^{(4)} - ¼ F_{ab} F^{ab}`, conformal tracelessness of
4D Maxwell stress-energy, and equivalence between 5D vacuum and 4D Einstein–Maxwell equations,
on the upstream `CoordinateMetric 3` and covariant real Lorentz tensors.

## i. Overview

At constant unit dilaton `φ = 1` on `D : KaluzaKleinData`, the horizontal Ricci tensor and
fifth-dimensional Ricci component combine to reduce the 5D scalar curvature `D.scalar5D` to the 4D
Einstein–Maxwell Lagrangian `R^{(4)} - ¼ F_{ab} F^{ab}`, and identify the horizontal 5D vacuum
Einstein equation with the 4D Einstein–Maxwell equations sourced by `maxwellStressEnergy`.

The reduction is carried out algebraically: the horizontal and fifth-dimensional Ricci components
`D.ricci5DHorizontal` and `D.ricci44` are defined directly by the stated component formulas rather
than derived from a five-dimensional coordinate curvature operator, so
`KaluzaKleinData.kaluza_miracle` certifies the agreement of the postulated components with the 4D
Einstein–Maxwell scalar.

## ii. Key results

- `maxwellFieldInvariant`, `maxwellStressEnergy`, `maxwellStressEnergy_trace_zero` : 4D Maxwell
  invariant, stress-energy tensor, and tracelessness on `CoordinateMetric 3`.
- `KaluzaKleinData.ricci44`, `KaluzaKleinData.ricci5DHorizontal`, `KaluzaKleinData.scalar5D`,
  `KaluzaKleinData.kaluza_miracle` : Kaluza miracle scalar reduction on `KaluzaKleinData`.
- `KaluzaKleinData.einstein4D_eq_zero_iff` : equivalence of 5D vacuum and 4D Einstein–Maxwell
  equations.

## iii. Table of contents

- A. Five-dimensional curvature reduction and Maxwell stress-energy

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
open scoped realLorentzTensor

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

/-- The metric contraction of the quadratic Maxwell form equals the Maxwell invariant. -/
lemma maxwellQuadratic_trace (D : KaluzaKleinData) (F : ℝT[3, .down, .down]) :
    (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d])) =
      maxwellFieldInvariant D F := by
  simp only [maxwellFieldInvariant]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The 4D Maxwell stress-energy tensor is traceless in four spacetime dimensions. -/
lemma maxwellStressEnergy_trace_zero (D : KaluzaKleinData) (F : ℝT[3, .down, .down])
    (hx : D.x ∈ D.M.domain) :
    (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b * maxwellStressEnergy D F a b) = 0 := by
  simp only [maxwellStressEnergy, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d])) =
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

/-- Horizontal four-dimensional Kaluza–Klein Ricci tensor
`R^{(5)}_{ab} = R^{(4)}_{ab} - ½ g^{cd} F_{ac} F_{bd}` in the unit-dilaton (`φ = 1`)
compactification. -/
noncomputable def KaluzaKleinData.ricci5DHorizontal (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down])
    (a b : Fin 1 ⊕ Fin 3) : ℝ :=
  (Tensor.basis _).repr R4 ![a, b] - (1 / 2) *
    ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d]

/-- Five-dimensional Kaluza–Klein scalar curvature `R^{(5)} = g^{ab} R^{(5)}_{ab} + R^{(5)}_{44}`
in the unit-dilaton (`φ = 1`) compactification. -/
noncomputable def KaluzaKleinData.scalar5D (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) : ℝ :=
  (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
    D.M.ginvComp D.x a b * D.ricci5DHorizontal R4 F a b) + D.ricci44 F

/-- The Kaluza miracle: the 5D Einstein–Hilbert scalar curvature `R^{(5)}` reduces identically to
the 4D Einstein–Maxwell Lagrangian `R^{(4)} - ¼ F_{ab} F^{ab}`. -/
lemma KaluzaKleinData.kaluza_miracle (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down]) :
    D.scalar5D R4 F =
      (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
        D.M.ginvComp D.x a b * (Tensor.basis _).repr R4 ![a, b]) -
        (1 / 4) * maxwellFieldInvariant D F := by
  simp only [KaluzaKleinData.scalar5D, KaluzaKleinData.ricci5DHorizontal,
    KaluzaKleinData.ricci44, mul_sub, Finset.sum_sub_distrib]
  have hF : (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
      D.M.ginvComp D.x a b *
        ((1 / 2) * ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d])) =
      (1 / 2) * maxwellFieldInvariant D F := by
    calc (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x a b *
            ((1 / 2) * ∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
              D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d]))
        = (1 / 2) * (∑ a : Fin 1 ⊕ Fin 3, ∑ b : Fin 1 ⊕ Fin 3,
          D.M.ginvComp D.x a b *
            (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
              D.M.ginvComp D.x c d * (Tensor.basis _).repr F ![a, c] * (Tensor.basis _).repr F ![b, d])) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = (1 / 2) * maxwellFieldInvariant D F := by rw [maxwellQuadratic_trace]
  rw [hF]
  ring

/-- Vanishing of the 5D horizontal Kaluza–Klein Einstein tensor `G^{(5)}_{ab} = R^{(5)}_{ab} -
½ g_{ab} R^{(5)} = 0` is equivalent to the 4D Einstein–Maxwell equation
`G^{(4)}_{ab} = ½ T^{EM}_{ab}`. -/
lemma KaluzaKleinData.einstein4D_eq_zero_iff (D : KaluzaKleinData)
    (R4 : ℝT[3, .down, .down]) (F : ℝT[3, .down, .down])
    (a b : Fin 1 ⊕ Fin 3) :
    D.ricci5DHorizontal R4 F a b -
        (1 / 2) * D.M.gComp D.x a b * D.scalar5D R4 F = 0 ↔
      (Tensor.basis _).repr R4 ![a, b] -
          (1 / 2) * D.M.gComp D.x a b *
            (∑ c : Fin 1 ⊕ Fin 3, ∑ d : Fin 1 ⊕ Fin 3,
              D.M.ginvComp D.x c d * (Tensor.basis _).repr R4 ![c, d]) =
        (1 / 2) * maxwellStressEnergy D F a b := by
  rw [D.kaluza_miracle]
  simp only [KaluzaKleinData.ricci5DHorizontal, maxwellStressEnergy]
  constructor <;> intro h <;> linarith

end KaluzaKlein

end Modified

end GeneralRelativity
