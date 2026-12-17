/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.LorenzGauge
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TTWave

/-!

# Linearized Einstein equations in wave gauge

The linearized-gravity module proves that, in Lorenz gauge, the linearized Einstein tensor is
`-(1/2) □ h̄`. This file records the resulting wave-gauge interface explicitly: a perturbation is a
linearized vacuum solution when it is `C²`, satisfies the gauge condition near the point, and
solves the component wave equations `□ h̄_{ij} = 0`. Perturbations are bundled as the
`MetricPerturbation`, whose symmetry is part of the structure.

This is the coordinate-level starting point for the linearized Einstein layer; it is not a
manifold-level derivation of the linearized equations.

## i. Overview

A `WaveGaugePerturbation` collects the three conditions used to solve the linearized vacuum
equations: pointwise `C²` regularity, the Lorenz gauge condition on a neighborhood, and vanishing
of the flat d'Alembertian on every component of the trace-reversed perturbation. The
transverse-traceless plane wave satisfies these conditions for every `C²` profile, and any
wave-gauge perturbation has vanishing linearized Einstein tensor.

## ii. Key results

- `WaveGaugePerturbation` : the wave-gauge form of the linearized vacuum equations at a point.
- `ttWave_waveGauge` : the transverse-traceless plane wave is a wave-gauge perturbation.
- `linearizedEinstein_eq_zero_of_waveGauge` : a wave-gauge perturbation solves the linearized
  vacuum equations `G^{(1)}_{ij} = 0`.

## iii. Table of contents

- A. Wave-gauge perturbations

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019, Ch. 7.
  [ref: Carroll1997]
* R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Ch. 7.
  [ref: wald_1984_general_relativity]
-/

@[expose] public section

open scoped Topology SpaceTime

namespace GeneralRelativity

namespace Metrics.Linearized

/-!

## A. Wave-gauge perturbations

A perturbation in wave gauge is smooth to second order, satisfies the Lorenz gauge condition near
the point, and its trace-reversed components solve the flat wave equation.

-/

/-- A metric perturbation satisfying the wave-gauge form of the linearized vacuum equations at a
point. -/
structure WaveGaugePerturbation (P : MetricPerturbation 3) (x : SpaceTime 3) : Prop where
  /-- Every component is `C²` at the point. -/
  smooth : P.IsC2At x
  /-- The Lorenz gauge condition holds on a neighborhood. -/
  gauge : ∀ᶠ y in nhds x, ∀ k : Fin 1 ⊕ Fin 3, IsLorenzGauge P y k
  /-- The trace-reversed perturbation solves the component wave equations. -/
  wave : ∀ i j : Fin 1 ⊕ Fin 3,
    CoordinateMetric.minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x = 0

/-- The transverse-traceless plane wave is a wave-gauge perturbation. -/
lemma ttWave_waveGauge (hPlus hCross : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : SpaceTime 3) :
    WaveGaugePerturbation (ttWave hPlus hCross f) x := by
  have hc : (ttWave hPlus hCross f).IsC2At x := ttWave_isC2At hPlus hCross f hf x
  have hlz : ∀ᶠ y in nhds x, ∀ k : Fin 1 ⊕ Fin 3,
      IsLorenzGauge (ttWave hPlus hCross f) y k :=
    Filter.Eventually.of_forall fun y k => ttWave_lorenz_gauge hPlus hCross f y k
  refine { smooth := hc, gauge := hlz, wave := ?_ }
  intro i j
  have hG := ttWave_linearizedEinstein_zero hPlus hCross f hf x i j
  rw [linearizedEinstein_lorenz_gauge (ttWave hPlus hCross f) x hc hlz i j] at hG
  linarith

/-- A wave-gauge perturbation is a linearized vacuum solution: `G^{(1)}_{ij} = 0`. -/
lemma linearizedEinstein_eq_zero_of_waveGauge (P : MetricPerturbation 3) (x : SpaceTime 3)
    (S : WaveGaugePerturbation P x) (i j : Fin 1 ⊕ Fin 3) :
    linearizedEinstein P x i j = 0 := by
  rw [linearizedEinstein_lorenz_gauge P x S.smooth S.gauge i j]
  simp [S.wave i j]

end Metrics.Linearized

end GeneralRelativity
