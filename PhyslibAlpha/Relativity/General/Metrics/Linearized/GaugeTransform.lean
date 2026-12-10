/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinCurv
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# Linearized diffeomorphism gauge transformations

Pure-gauge shifts `δh_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ` and gauge invariance of the linearized Riemann,
Ricci, and Einstein tensors under infinitesimal coordinate transformations.

## i. Overview

An infinitesimal coordinate transformation induces the pure-gauge metric perturbation
`pureGauge ξ` and transforms `P` to `gaugeTransform P ξ = P.add (pureGauge ξ)`.

## ii. Key results

- `pureGauge`, `gaugeTransform` : pure-gauge perturbation and linearized gauge transformation.

## iii. Table of contents

- A. Gauge transformations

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

/-- Pure-gauge metric perturbation `δh_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ`. -/
noncomputable def pureGauge (ξ : SpaceTime d → SpaceTime d) : MetricPerturbation d where
  h x := CoordinateMetric.covTensorOfComp (fun μ ν =>
    ∂_ μ (fun z => ξ z ν) x + ∂_ ν (fun z => ξ z μ) x)
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro μ ν
    simp [add_comm])

/-- Infinitesimal coordinate gauge transformation `h' = h + δh`. -/
noncomputable def gaugeTransform (P : MetricPerturbation d)
    (ξ : SpaceTime d → SpaceTime d) : MetricPerturbation d :=
  P.add (pureGauge ξ)

end Metrics.Linearized

end GeneralRelativity