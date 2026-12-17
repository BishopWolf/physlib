/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.MinkowskiDalembertian
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinCurv
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TraceReversed
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.Ring

/-!

# Lorenz gauge

## i. Overview

The divergence `∂^i h̄_{ij}` of a trace-reversed perturbation is a vector, and in the Lorenz
(harmonic, de Donder) gauge it vanishes. That condition is what makes the linearized Einstein
equations a wave equation: away from the source the trace-reversed perturbation then satisfies
`□h̄_{ij} = 0` rather than a coupled system. The gauge is reachable because a pure-gauge shift
`δh_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ` shifts the divergence by a flat d'Alembertian of `ξ`, which can be
solved for any prescribed divergence. The module defines the divergence of a trace-reversed
perturbation and the gauge condition itself; the flat wave operator to which the condition
simplifies the field equations is `minkowskiDalembertian`, in the spacetime derivative tree.

## ii. Key results

- `lorenzDivergence` : the divergence `∂^i h̄_{ij}` of the trace-reversed perturbation.
- `lorenzDivergence_def` : the divergence as a double contraction of the perturbation gradient with
  the flat inverse metric.
- `IsLorenzGauge` : the Lorenz gauge condition `∂^i h̄_{ij} = 0`, whose vanishing simplifies the
  field equations to a wave equation.
- `perturbationTrace_eq_sum_diag`, `minkowskiDalembertian_eq_sum_diag`,
  `lorenzDivergence_eq_sum_diag` : diagonal-sum forms of the trace, flat wave operator, and
  Lorenz divergence in four spacetime dimensions.
- `linearizedChristoffel_trace`, `linearizedRicci_in_traceReversed`,
  `linearizedRicciScalar_in_traceReversed`, `linearizedEinstein_in_traceReversed` : expansion of
  the linearized curvature tensors in `P.traceReversed`, `lorenzDivergence`, and the flat wave
  operator.
- `linearizedEinstein_lorenz_gauge` : in Lorenz gauge the linearized Einstein tensor reduces to
  `-(1/2) □_η h̄_{ij}`.

## iii. Table of contents

- A. Lorenz gauge
- B. Wave equation reduction

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

variable {d : ℕ}

/-!

## A. Lorenz gauge

Contracting the derivatives of the trace-reversed perturbation with the flat inverse metric gives
the Lorenz gauge divergence `∂^j h̄_{ij}`, whose vanishing is the Lorenz (de Donder) gauge
condition. In this gauge the linearized Einstein equations reduce to a wave equation for `h̄`.

-/

/-- The Lorenz gauge divergence `∂^i h̄_{ij} = η^{ik} ∂_k h̄_{ij}` of a trace-reversed
perturbation, the flat-inverse-metric contraction of the gradient of `h̄`. -/
noncomputable def lorenzDivergence (P : MetricPerturbation d) (x : SpaceTime d)
    (j : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ i : Fin 1 ⊕ Fin d, ∑ k : Fin 1 ⊕ Fin d,
    (CoordinateMetric.minkowski d).ginvComp x i k *
      ∂_ k (fun z => (P.traceReversed).hComp z i j) x

/-- The divergence is a double contraction of the gradient of the trace-reversed perturbation with
the flat inverse metric, `∂^i h̄_{ij} = η^{ik} ∂_k h̄_{ij}`. -/
lemma lorenzDivergence_def (P : MetricPerturbation d) (x : SpaceTime d) (j : Fin 1 ⊕ Fin d) :
    lorenzDivergence P x j =
      ∑ i : Fin 1 ⊕ Fin d, ∑ k : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i k *
          ∂_ k (fun z => (P.traceReversed).hComp z i j) x := rfl

/-- The Lorenz gauge condition `∂^j h̄_{ij} = 0`. -/
def IsLorenzGauge (P : MetricPerturbation d) (x : SpaceTime d) (j : Fin 1 ⊕ Fin d) : Prop :=
  lorenzDivergence P x j = 0

/-!

## B. Wave equation reduction

In four spacetime dimensions the flat metric is diagonal, so the double sums defining the trace,
the divergence, the d'Alembertian, and the linearized Christoffel symbols collapse to diagonal
sums. Expressing the linearized Ricci tensor in terms of `P.traceReversed` and
`lorenzDivergence P`, the scalar curvature terms cancel in the linearized Einstein tensor, and in
Lorenz gauge the result is the flat wave operator `-(1/2) □_η h̄_{ij}`.

-/

private lemma minkowski_gComp_eq (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (CoordinateMetric.minkowski 3).gComp x μ ν = minkowskiMatrix μ ν := by
  simp [CoordinateMetric.gComp, CoordinateMetric.minkowski, CoordinateMetric.const,
    CoordinateMetric.ofInvLeft, realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]

private lemma minkowski_ginvComp_eq (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (CoordinateMetric.minkowski 3).ginvComp x μ ν = minkowskiMatrix μ ν := by
  simp [CoordinateMetric.ginvComp, CoordinateMetric.minkowski, CoordinateMetric.const,
    CoordinateMetric.ofInvLeft, realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix]

private lemma minkowskiMatrix_symm_apply (i j : Fin 1 ⊕ Fin 3) :
    minkowskiMatrix i j = minkowskiMatrix j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [minkowskiMatrix.off_diag_zero h, minkowskiMatrix.off_diag_zero (Ne.symm h)]

private lemma sum_minkowskiMatrix_mul (F : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ) :
    (∑ i, ∑ j, minkowskiMatrix i j * F i j) =
      ∑ i, minkowskiMatrix i i * F i i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  intro j hji
  rw [minkowskiMatrix.off_diag_zero (Ne.symm hji), zero_mul]

/-- The Minkowski trace in four spacetime dimensions reduces to its diagonal components. -/
lemma perturbationTrace_eq_sum_diag (P : MetricPerturbation 3) (x : SpaceTime 3) :
    perturbationTrace P x = ∑ i, minkowskiMatrix i i * P.hComp x i i := by
  rw [perturbationTrace_def]
  simp_rw [minkowski_ginvComp_eq]
  exact sum_minkowskiMatrix_mul (fun i j => P.hComp x i j)

/-- The Minkowski d'Alembertian in four spacetime dimensions reduces to its diagonal components. -/
lemma minkowskiDalembertian_eq_sum_diag (φ : SpaceTime 3 → ℝ) (x : SpaceTime 3) :
    CoordinateMetric.minkowskiDalembertian φ x =
      ∑ i, minkowskiMatrix i i * ∂_ i (fun y => ∂_ i φ y) x := by
  rw [CoordinateMetric.minkowskiDalembertian_def]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fintype.sum_eq_single μ]
  · rw [minkowski_ginvComp_eq]
  · intro ν hνμ
    rw [minkowski_ginvComp_eq, minkowskiMatrix.off_diag_zero (Ne.symm hνμ), zero_mul]

/-- The Lorenz divergence in four spacetime dimensions reduces to its diagonal components. -/
lemma lorenzDivergence_eq_sum_diag (P : MetricPerturbation 3) (x : SpaceTime 3)
    (j : Fin 1 ⊕ Fin 3) :
    lorenzDivergence P x j =
      ∑ i, minkowskiMatrix i i * ∂_ i (fun z => P.traceReversed.hComp z i j) x := by
  rw [lorenzDivergence_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  · rw [minkowski_ginvComp_eq]
  · intro k hki
    rw [minkowski_ginvComp_eq, minkowskiMatrix.off_diag_zero (Ne.symm hki), zero_mul]

private lemma linearizedChristoffel_eq_diag (P : MetricPerturbation 3) (x : SpaceTime 3)
    (ρ μ ν : Fin 1 ⊕ Fin 3) :
    linearizedChristoffel P x ρ μ ν =
      (1 / 2) * minkowskiMatrix ρ ρ *
        (∂_ μ (fun z => P.hComp z ν ρ) x
          + ∂_ ν (fun z => P.hComp z μ ρ) x
          - ∂_ ρ (fun z => P.hComp z μ ν) x) := by
  rw [linearizedChristoffel]
  have hsum : (∑ l, (CoordinateMetric.minkowski 3).ginvComp x ρ l *
      (∂_ μ (fun z => P.hComp z ν l) x + ∂_ ν (fun z => P.hComp z μ l) x
        - ∂_ l (fun z => P.hComp z μ ν) x)) =
      minkowskiMatrix ρ ρ *
        (∂_ μ (fun z => P.hComp z ν ρ) x + ∂_ ν (fun z => P.hComp z μ ρ) x
          - ∂_ ρ (fun z => P.hComp z μ ν) x) := by
    rw [Fintype.sum_eq_single ρ]
    · rw [minkowski_ginvComp_eq]
    · intro l hl
      rw [minkowski_ginvComp_eq, minkowskiMatrix.off_diag_zero (Ne.symm hl), zero_mul]
  rw [hsum]
  ring

private lemma linearizedRicciScalar_eq_sum_diag (P : MetricPerturbation 3) (x : SpaceTime 3) :
    linearizedRicciScalar P x =
      ∑ i, minkowskiMatrix i i * linearizedRicci P x i i := by
  rw [linearizedRicciScalar_def]
  simp_rw [minkowski_ginvComp_eq]
  exact sum_minkowskiMatrix_mul (fun i j => linearizedRicci P x i j)

private lemma linearizedEinstein_eq_diag (P : MetricPerturbation 3) (x : SpaceTime 3)
    (i j : Fin 1 ⊕ Fin 3) :
    linearizedEinstein P x i j =
      linearizedRicci P x i j - (1 / 2) * minkowskiMatrix i j * linearizedRicciScalar P x := by
  rw [linearizedEinstein_def, minkowski_gComp_eq]

private lemma linearizedChristoffel_trace (P : MetricPerturbation 3) (y : SpaceTime 3)
    (hP : ∀ a b, DifferentiableAt ℝ (fun z => P.hComp z a b) y)
    (i : Fin 1 ⊕ Fin 3) :
    (∑ r : Fin 1 ⊕ Fin 3, linearizedChristoffel P y r r i) =
      (1 / 2) * ∂_ i (fun z => perturbationTrace P z) y := by
  have hterm : ∀ r, linearizedChristoffel P y r r i =
      (1 / 2) * minkowskiMatrix r r * ∂_ i (fun z => P.hComp z r r) y := by
    intro r
    rw [linearizedChristoffel_eq_diag]
    have hsym : (fun z => P.hComp z i r) = fun z => P.hComp z r i :=
      funext fun z => P.hComp_symm z i r
    rw [hsym]
    ring
  simp_rw [hterm]
  have hsum : (∑ r, (1 / 2 : ℝ) * minkowskiMatrix r r *
      ∂_ i (fun z => P.hComp z r r) y) =
      (1 / 2) * ∂_ i (fun z => ∑ r, minkowskiMatrix r r * P.hComp z r r) y := by
    rw [SpaceTime.deriv_sum_at i (fun r z => minkowskiMatrix r r * P.hComp z r r) (x := y)
      (fun r => (hP r r).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [SpaceTime.deriv_const_mul_at i (minkowskiMatrix r r) (x := y) (hP r r), mul_assoc]
  have htr : (fun z => perturbationTrace P z) =
      fun z => ∑ r, minkowskiMatrix r r * P.hComp z r r :=
    funext fun z => perturbationTrace_eq_sum_diag P z
  rw [hsum, htr]

private lemma pd_linearizedChristoffel_diag (P : MetricPerturbation 3) (x : SpaceTime 3)
    (hP : P.IsC2At x) (i j : Fin 1 ⊕ Fin 3) :
    (∑ r, ∂_ j (fun y => linearizedChristoffel P y r r i) x) =
      -(1 / 2) * ∂_ j (fun y => ∂_ i (fun z => perturbationTrace P.traceReversed z) y) x := by
  rw [← SpaceTime.deriv_sum_at j (fun r y => linearizedChristoffel P y r r i) (x := x)
    (fun r => differentiableAt_linearizedChristoffel hP r r i)]
  have hcongr : (fun y => ∑ r, linearizedChristoffel P y r r i) =ᶠ[nhds x]
      fun y => -(1 / 2) * ∂_ i (fun z => perturbationTrace P.traceReversed z) y := by
    filter_upwards [hP.eventually] with y hy
    rw [linearizedChristoffel_trace P y
      (fun a b => (hy a b).differentiableAt (by norm_num)) i]
    have hT : (fun z => perturbationTrace P z) =
        fun z => -perturbationTrace P.traceReversed z := by
      funext z
      have h := MetricPerturbation.traceReversed_trace P z
      rw [h]
      ring
    rw [hT]
    have hdneg : ∂_ i (fun z => -perturbationTrace P.traceReversed z) y =
        -∂_ i (fun z => perturbationTrace P.traceReversed z) y :=
      SpaceTime.deriv_neg_at i (fun z => perturbationTrace P.traceReversed z) y
    rw [hdneg]
    ring
  rw [SpaceTime.deriv_congr_nhds j (x := x) hcongr]
  have hdiff : DifferentiableAt ℝ
      (fun y => ∂_ i (fun z => perturbationTrace P.traceReversed z) y) x :=
    SpaceTime.deriv_differentiableAt i
      (contDiffAt_perturbationTrace P.traceReversed hP.traceReversed)
  rw [SpaceTime.deriv_const_mul_at j (-(1 / 2)) (x := x) hdiff]

private lemma linearizedChristoffel_eventuallyEq_traceReversed (P : MetricPerturbation 3)
    (x : SpaceTime 3) (hP : P.IsC2At x) (i j r : Fin 1 ⊕ Fin 3) :
    (fun y => linearizedChristoffel P y r j i) =ᶠ[nhds x] fun y =>
      (1 / 2) * minkowskiMatrix r r *
        (∂_ i (fun z => P.traceReversed.hComp z r j) y
          + ∂_ j (fun z => P.traceReversed.hComp z r i) y
          - ∂_ r (fun z => P.traceReversed.hComp z j i) y)
        - (1 / 4) * minkowskiMatrix r r * (minkowskiMatrix r j *
            ∂_ i (fun z => perturbationTrace P.traceReversed z) y
          + minkowskiMatrix r i *
            ∂_ j (fun z => perturbationTrace P.traceReversed z) y
          - minkowskiMatrix j i *
            ∂_ r (fun z => perturbationTrace P.traceReversed z) y) := by
  filter_upwards [hP.eventually] with y hy
  have hb_c2 : P.traceReversed.IsC2At y := hy.traceReversed
  have hT_c2 : ContDiffAt ℝ 2 (fun z => perturbationTrace P.traceReversed z) y :=
    contDiffAt_perturbationTrace P.traceReversed hb_c2
  have hcd : ∀ p q, (fun z => P.hComp z p q) = fun z =>
      P.traceReversed.hComp z p q
        - (1 / 2) * minkowskiMatrix p q * perturbationTrace P.traceReversed z := by
    intro p q; funext z
    have hi := congrArg (fun M : MetricPerturbation 3 => M.hComp z p q)
      (MetricPerturbation.traceReversed_involutive P)
    rw [← hi, MetricPerturbation.hComp_traceReversed, minkowski_gComp_eq]
    norm_num
  have d_b : ∀ p q, DifferentiableAt ℝ (fun z => P.traceReversed.hComp z p q) y :=
    fun p q => (hb_c2 p q).differentiableAt (by norm_num)
  have d_T : DifferentiableAt ℝ (fun z => perturbationTrace P.traceReversed z) y :=
    hT_c2.differentiableAt (by norm_num)
  rw [linearizedChristoffel_eq_diag, hcd i r, hcd j r, hcd j i]
  rw [SpaceTime.deriv_sub_at j (x := y) (d_b i r) (d_T.const_mul _),
    SpaceTime.deriv_sub_at i (x := y) (d_b j r) (d_T.const_mul _),
    SpaceTime.deriv_sub_at r (x := y) (d_b j i) (d_T.const_mul _),
    SpaceTime.deriv_const_mul_at j (1 / 2 * minkowskiMatrix i r) (x := y) d_T,
    SpaceTime.deriv_const_mul_at i (1 / 2 * minkowskiMatrix j r) (x := y) d_T,
    SpaceTime.deriv_const_mul_at r (1 / 2 * minkowskiMatrix j i) (x := y) d_T]
  rw [minkowskiMatrix_symm_apply i r, minkowskiMatrix_symm_apply j r]
  have hsym1 : (fun z => P.traceReversed.hComp z i r) =
      fun z => P.traceReversed.hComp z r i :=
    funext fun z => P.traceReversed.hComp_symm z i r
  have hsym2 : (fun z => P.traceReversed.hComp z j r) =
      fun z => P.traceReversed.hComp z r j :=
    funext fun z => P.traceReversed.hComp_symm z j r
  rw [hsym1, hsym2]
  ring

private lemma deriv_traceReversed_differentiableAt (P : MetricPerturbation 3)
    (x : SpaceTime 3) (hP : P.IsC2At x) (p q μ : Fin 1 ⊕ Fin 3) :
    DifferentiableAt ℝ (∂_ μ fun z => P.traceReversed.hComp z p q) x :=
  SpaceTime.deriv_differentiableAt μ (hP.traceReversed p q)

private lemma deriv_perturbationTrace_traceReversed_differentiableAt
    (P : MetricPerturbation 3) (x : SpaceTime 3) (hP : P.IsC2At x)
    (μ : Fin 1 ⊕ Fin 3) :
    DifferentiableAt ℝ (∂_ μ fun z => perturbationTrace P.traceReversed z) x :=
  SpaceTime.deriv_differentiableAt μ
    (contDiffAt_perturbationTrace P.traceReversed hP.traceReversed)

private lemma sum_eta_diag_mul_deriv_perturbationTrace (P : MetricPerturbation 3)
    (x : SpaceTime 3) (k l : Fin 1 ⊕ Fin 3) :
    (∑ r, (1 / 4 : ℝ) * (minkowskiMatrix r r * minkowskiMatrix r k) *
      ∂_ l (fun y => ∂_ r (fun z => perturbationTrace P.traceReversed z) y) x)
      = (1 / 4) * ∂_ l (fun y => ∂_ k (fun z => perturbationTrace P.traceReversed z) y) x := by
  rw [Fintype.sum_eq_single k]
  · rw [minkowskiMatrix.η_apply_mul_η_apply_diag k]
    ring
  · intro r hrk
    rw [minkowskiMatrix.off_diag_zero hrk]
    ring

private lemma pd_linearizedChristoffel_traceReversed (P : MetricPerturbation 3) (x : SpaceTime 3)
    (hP : P.IsC2At x) (i j r : Fin 1 ⊕ Fin 3) :
    ∂_ r (fun y => linearizedChristoffel P y r j i) x =
      (1 / 2) * minkowskiMatrix r r *
        ∂_ i (fun y => ∂_ r (fun z => P.traceReversed.hComp z r j) y) x
      + (1 / 2) * minkowskiMatrix r r *
        ∂_ j (fun y => ∂_ r (fun z => P.traceReversed.hComp z r i) y) x
      - (1 / 2) * minkowskiMatrix r r *
        ∂_ r (fun y => ∂_ r (fun z => P.traceReversed.hComp z j i) y) x
      - (1 / 4) * (minkowskiMatrix r r * minkowskiMatrix r j) *
          ∂_ i (fun y => ∂_ r (fun z => perturbationTrace P.traceReversed z) y) x
      - (1 / 4) * (minkowskiMatrix r r * minkowskiMatrix r i) *
          ∂_ j (fun y => ∂_ r (fun z => perturbationTrace P.traceReversed z) y) x
      + (1 / 4) * minkowskiMatrix j i *
          (minkowskiMatrix r r *
            ∂_ r (fun y => ∂_ r (fun z => perturbationTrace P.traceReversed z) y) x) := by
  have hb := hP.traceReversed
  have hT := contDiffAt_perturbationTrace P.traceReversed hb
  have db := deriv_traceReversed_differentiableAt P x hP
  have dT := deriv_perturbationTrace_traceReversed_differentiableAt P x hP
  have hsumdb : DifferentiableAt ℝ (fun y =>
      ∂_ i (fun z => P.traceReversed.hComp z r j) y
        + ∂_ j (fun z => P.traceReversed.hComp z r i) y) x := by
    convert (db r j i).add (db r i j) using 1
  have hsumdT : DifferentiableAt ℝ (fun y =>
      minkowskiMatrix r j *
          ∂_ i (fun z => perturbationTrace P.traceReversed z) y
        + minkowskiMatrix r i *
          ∂_ j (fun z => perturbationTrace P.traceReversed z) y) x := by
    convert ((dT i).const_mul _).add ((dT j).const_mul _) using 1
  have h1inner : DifferentiableAt ℝ (fun y =>
      ∂_ i (fun z => P.traceReversed.hComp z r j) y
        + ∂_ j (fun z => P.traceReversed.hComp z r i) y
        - ∂_ r (fun z => P.traceReversed.hComp z j i) y) x :=
    hsumdb.sub (db j i r)
  have h2inner : DifferentiableAt ℝ (fun y =>
      minkowskiMatrix r j *
          ∂_ i (fun z => perturbationTrace P.traceReversed z) y
        + minkowskiMatrix r i *
          ∂_ j (fun z => perturbationTrace P.traceReversed z) y
        - minkowskiMatrix j i *
          ∂_ r (fun z => perturbationTrace P.traceReversed z) y) x :=
    hsumdT.sub ((dT r).const_mul _)
  rw [SpaceTime.deriv_congr_nhds r (x := x)
      (linearizedChristoffel_eventuallyEq_traceReversed P x hP i j r),
    SpaceTime.deriv_sub_at r (x := x) (h1inner.const_mul _) (h2inner.const_mul _),
    SpaceTime.deriv_const_mul_at r (1 / 2 * minkowskiMatrix r r) (x := x) h1inner,
    SpaceTime.deriv_const_mul_at r (1 / 4 * minkowskiMatrix r r) (x := x) h2inner,
    SpaceTime.deriv_sub_at r (x := x) hsumdb (db j i r),
    SpaceTime.deriv_add_at r (x := x) (db r j i) (db r i j),
    SpaceTime.deriv_sub_at r (x := x) hsumdT ((dT r).const_mul _),
    SpaceTime.deriv_add_at r (x := x) ((dT i).const_mul _) ((dT j).const_mul _),
    SpaceTime.deriv_const_mul_at r (minkowskiMatrix r j) (x := x) (dT i),
    SpaceTime.deriv_const_mul_at r (minkowskiMatrix r i) (x := x) (dT j),
    SpaceTime.deriv_const_mul_at r (minkowskiMatrix j i) (x := x) (dT r),
    SpaceTime.deriv_comm_at r i (hb r j), SpaceTime.deriv_comm_at r j (hb r i),
    SpaceTime.deriv_comm_at r i hT, SpaceTime.deriv_comm_at r j hT]
  ring

private lemma pd_lorenzDivergence (P : MetricPerturbation 3) (x : SpaceTime 3)
    (hP : P.IsC2At x) (i j : Fin 1 ⊕ Fin 3) :
    ∂_ i (fun y => lorenzDivergence P y j) x = ∑ r,
      minkowskiMatrix r r * ∂_ i (fun y => ∂_ r (fun z => P.traceReversed.hComp z r j) y) x := by
  have hcongr : (fun y => lorenzDivergence P y j) =ᶠ[nhds x]
      fun y => ∑ r, minkowskiMatrix r r *
        ∂_ r (fun z => P.traceReversed.hComp z r j) y :=
    Filter.Eventually.of_forall fun y => lorenzDivergence_eq_sum_diag P y j
  rw [SpaceTime.deriv_congr_nhds i (x := x) hcongr]
  rw [SpaceTime.deriv_sum_at i (fun r y => minkowskiMatrix r r *
      ∂_ r (fun z => P.traceReversed.hComp z r j) y) (x := x)
    (fun r => (deriv_traceReversed_differentiableAt P x hP r j r).const_mul _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [SpaceTime.deriv_const_mul_at i (minkowskiMatrix r r) (x := x)
    (deriv_traceReversed_differentiableAt P x hP r j r)]

/-- Expansion of `linearizedRicci P x i j` in terms of `P.traceReversed` and
`lorenzDivergence P`. -/
lemma linearizedRicci_in_traceReversed (P : MetricPerturbation 3) (x : SpaceTime 3)
    (hP : P.IsC2At x) (i j : Fin 1 ⊕ Fin 3) :
    linearizedRicci P x i j =
      -(1 / 2) * CoordinateMetric.minkowskiDalembertian
          (fun y => P.traceReversed.hComp y i j) x
        + (1 / 2) * ∂_ i (fun y => lorenzDivergence P y j) x
        + (1 / 2) * ∂_ j (fun y => lorenzDivergence P y i) x
        + (1 / 4) * minkowskiMatrix i j *
          CoordinateMetric.minkowskiDalembertian
            (fun y => perturbationTrace P.traceReversed y) x := by
  have hT := contDiffAt_perturbationTrace P.traceReversed hP.traceReversed
  have hbox_sym : CoordinateMetric.minkowskiDalembertian
        (fun y => P.traceReversed.hComp y j i) x =
      CoordinateMetric.minkowskiDalembertian
        (fun y => P.traceReversed.hComp y i j) x := by
    have hbs : (fun y => P.traceReversed.hComp y j i) =
        fun y => P.traceReversed.hComp y i j :=
      funext fun y => P.traceReversed.hComp_symm y j i
    rw [hbs]
  simp only [linearizedRicci, linearizedRiemann, Finset.sum_sub_distrib,
    pd_linearizedChristoffel_traceReversed P x hP,
    pd_linearizedChristoffel_diag P x hP i j, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pd_lorenzDivergence P x hP i j, pd_lorenzDivergence P x hP j i, ← hbox_sym,
    minkowskiMatrix_symm_apply i j,
    sum_eta_diag_mul_deriv_perturbationTrace P x j i,
    sum_eta_diag_mul_deriv_perturbationTrace P x i j,
    SpaceTime.deriv_comm_at j i hT]
  have hs1 : (∑ r, (1 / 2 : ℝ) * minkowskiMatrix r r *
      ∂_ i (fun y => ∂_ r (fun z => P.traceReversed.hComp z r j) y) x)
      = (1 / 2) * ∑ r, minkowskiMatrix r r *
        ∂_ i (fun y => ∂_ r (fun z => P.traceReversed.hComp z r j) y) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hs2 : (∑ r, (1 / 2 : ℝ) * minkowskiMatrix r r *
      ∂_ j (fun y => ∂_ r (fun z => P.traceReversed.hComp z r i) y) x)
      = (1 / 2) * ∑ r, minkowskiMatrix r r *
        ∂_ j (fun y => ∂_ r (fun z => P.traceReversed.hComp z r i) y) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hs3 : (∑ r, (1 / 2 : ℝ) * minkowskiMatrix r r *
      ∂_ r (fun y => ∂_ r (fun z => P.traceReversed.hComp z j i) y) x)
      = (1 / 2) * CoordinateMetric.minkowskiDalembertian
          (fun y => P.traceReversed.hComp y j i) x := by
    rw [minkowskiDalembertian_eq_sum_diag]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1, hs2, hs3]
  simp only [minkowskiDalembertian_eq_sum_diag]
  ring

private lemma minkowskiDalembertian_perturbationTrace (Q : MetricPerturbation 3)
    (x : SpaceTime 3) (hQ : Q.IsC2At x) :
    (∑ i, minkowskiMatrix i i *
      CoordinateMetric.minkowskiDalembertian (fun y => Q.hComp y i i) x) =
      CoordinateMetric.minkowskiDalembertian (fun y => perturbationTrace Q y) x := by
  have htr : (fun z => perturbationTrace Q z) =
      fun z => ∑ i, minkowskiMatrix i i * Q.hComp z i i :=
    funext fun z => perturbationTrace_eq_sum_diag Q z
  have hd2 : ∀ μ, ∂_ μ (fun y => ∂_ μ (fun z => perturbationTrace Q z) y) x =
      ∑ i, minkowskiMatrix i i *
        ∂_ μ (fun y => ∂_ μ (fun z => Q.hComp z i i) y) x := by
    intro μ
    have hd1 : ∀ y, (∀ i, DifferentiableAt ℝ (fun z => Q.hComp z i i) y) →
        ∂_ μ (fun z => perturbationTrace Q z) y =
          ∑ i, minkowskiMatrix i i * ∂_ μ (fun z => Q.hComp z i i) y := by
      intro y hy
      rw [htr]
      rw [SpaceTime.deriv_sum_at μ (fun i z => minkowskiMatrix i i * Q.hComp z i i)
        (x := y) (fun i => (hy i).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SpaceTime.deriv_const_mul_at μ (minkowskiMatrix i i) (x := y) (hy i)]
    have hev : (fun y => ∂_ μ (fun z => perturbationTrace Q z) y) =ᶠ[nhds x]
        fun y => ∑ i, minkowskiMatrix i i * ∂_ μ (fun z => Q.hComp z i i) y := by
      filter_upwards [hQ.eventually] with y hy
      exact hd1 y fun i => (hy i i).differentiableAt (by norm_num)
    rw [SpaceTime.deriv_congr_nhds μ (x := x) hev]
    rw [SpaceTime.deriv_sum_at μ (fun i y => minkowskiMatrix i i *
        ∂_ μ (fun z => Q.hComp z i i) y) (x := x)
      (fun i => (SpaceTime.deriv_differentiableAt μ (hQ i i)).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SpaceTime.deriv_const_mul_at μ (minkowskiMatrix i i) (x := x)
      (SpaceTime.deriv_differentiableAt μ (hQ i i))]
  simp only [minkowskiDalembertian_eq_sum_diag]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hd2 μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma linearizedRicciScalar_in_traceReversed (P : MetricPerturbation 3)
    (x : SpaceTime 3) (hP : P.IsC2At x) :
    linearizedRicciScalar P x =
      (1 / 2) * CoordinateMetric.minkowskiDalembertian
          (fun y => perturbationTrace P.traceReversed y) x
        + ∑ a, minkowskiMatrix a a *
          ∂_ a (fun y => lorenzDivergence P y a) x := by
  have hbox_trace : (∑ i, minkowskiMatrix i i *
      CoordinateMetric.minkowskiDalembertian
        (fun y => P.traceReversed.hComp y i i) x) =
      CoordinateMetric.minkowskiDalembertian
        (fun y => perturbationTrace P.traceReversed y) x :=
    minkowskiDalembertian_perturbationTrace P.traceReversed x hP.traceReversed
  have heta_sq : (∑ i : Fin 1 ⊕ Fin 3, minkowskiMatrix i i * minkowskiMatrix i i) = 4 := by
    simp
  rw [linearizedRicciScalar_eq_sum_diag]
  simp only [linearizedRicci_in_traceReversed P x hP, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i, minkowskiMatrix i i *
      (-(1 / 2) * CoordinateMetric.minkowskiDalembertian
        (fun y => P.traceReversed.hComp y i i) x)) =
      -(1 / 2) * CoordinateMetric.minkowskiDalembertian
        (fun y => perturbationTrace P.traceReversed y) x := by
    calc (∑ i, minkowskiMatrix i i *
          (-(1 / 2) * CoordinateMetric.minkowskiDalembertian
            (fun y => P.traceReversed.hComp y i i) x))
        = -(1 / 2) * ∑ i, minkowskiMatrix i i *
            CoordinateMetric.minkowskiDalembertian
              (fun y => P.traceReversed.hComp y i i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = -(1 / 2) * CoordinateMetric.minkowskiDalembertian
            (fun y => perturbationTrace P.traceReversed y) x := by
          rw [hbox_trace]
  have h4 : (∑ i : Fin 1 ⊕ Fin 3, minkowskiMatrix i i * ((1 / 4) * minkowskiMatrix i i *
      CoordinateMetric.minkowskiDalembertian
        (fun y => perturbationTrace P.traceReversed y) x)) =
      CoordinateMetric.minkowskiDalembertian
        (fun y => perturbationTrace P.traceReversed y) x := by
    calc (∑ i : Fin 1 ⊕ Fin 3, minkowskiMatrix i i * ((1 / 4) * minkowskiMatrix i i *
          CoordinateMetric.minkowskiDalembertian
            (fun y => perturbationTrace P.traceReversed y) x))
        = (1 / 4) * (∑ i, minkowskiMatrix i i * minkowskiMatrix i i) *
            CoordinateMetric.minkowskiDalembertian
              (fun y => perturbationTrace P.traceReversed y) x := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = CoordinateMetric.minkowskiDalembertian
            (fun y => perturbationTrace P.traceReversed y) x := by
          rw [heta_sq]; ring
  have h2 : (∑ i, minkowskiMatrix i i *
      ((1 / 2) * ∂_ i (fun y => lorenzDivergence P y i) x)) =
      (1 / 2) * ∑ a, minkowskiMatrix a a *
        ∂_ a (fun y => lorenzDivergence P y a) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h4, h2]
  ring

/-- Expansion of the linearized Einstein tensor in terms of `□ h̄` and `lorenzDivergence P`:
the trace scalar curvature term cancels identically. -/
lemma linearizedEinstein_in_traceReversed (P : MetricPerturbation 3) (x : SpaceTime 3)
    (hP : P.IsC2At x) (i j : Fin 1 ⊕ Fin 3) :
    linearizedEinstein P x i j =
      -(1 / 2) * CoordinateMetric.minkowskiDalembertian
          (fun y => P.traceReversed.hComp y i j) x
        + (1 / 2) * ∂_ i (fun y => lorenzDivergence P y j) x
        + (1 / 2) * ∂_ j (fun y => lorenzDivergence P y i) x
        - (1 / 2) * minkowskiMatrix i j * ∑ a,
          minkowskiMatrix a a * ∂_ a (fun y => lorenzDivergence P y a) x := by
  rw [linearizedEinstein_eq_diag]
  simp only [linearizedRicci_in_traceReversed P x hP i j,
    linearizedRicciScalar_in_traceReversed P x hP]
  ring

/-- In Lorenz gauge on a neighborhood of `x`, the linearized Einstein tensor reduces to the wave
equation `G^{(1)}_{ij} = -(1/2) □ h̄_{ij}`. -/
lemma linearizedEinstein_lorenz_gauge (P : MetricPerturbation 3) (x : SpaceTime 3)
    (hP : P.IsC2At x) (hlz : ∀ᶠ y in nhds x, ∀ k : Fin 1 ⊕ Fin 3, IsLorenzGauge P y k)
    (i j : Fin 1 ⊕ Fin 3) :
    linearizedEinstein P x i j =
      -(1 / 2) * CoordinateMetric.minkowskiDalembertian
          (fun y => P.traceReversed.hComp y i j) x := by
  have hdiv0 : ∀ μ k, ∂_ μ (fun y => lorenzDivergence P y k) x = 0 := by
    intro μ k
    have hev : (fun y => lorenzDivergence P y k) =ᶠ[nhds x] fun _ => 0 :=
      hlz.mono fun y hy => hy k
    rw [SpaceTime.deriv_congr_nhds μ (x := x) hev]
    exact SpaceTime.deriv_const_at μ 0 x
  rw [linearizedEinstein_in_traceReversed P x hP i j]
  simp [hdiv0]

end Metrics.Linearized

end GeneralRelativity