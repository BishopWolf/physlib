/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TraceReversed
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# Weak-field Newtonian perturbation

## i. Overview

Weak-field isotropic Newtonian metric perturbation.

## ii. Key results

- `newtonianPerturbation` : weak-field Newtonian metric perturbation.

## iii. Table of contents

- A. Weak-field Newtonian perturbation

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

variable {d : ℕ}

/-- Weak-field isotropic Newtonian metric perturbation `h_{μν} = -2 Φ δ_{μν}`. -/
noncomputable def newtonianPerturbation (Φ : SpaceTime d → ℝ) : MetricPerturbation d where
  h x := CoordinateMetric.covTensorOfComp (fun μ ν =>
    if μ = ν then -2 * Φ x else 0)
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro μ ν
    by_cases h : μ = ν
    · simp [h]
    · have h' : ¬ ν = μ := by simpa [eq_comm] using h
      simp [h, h'])

end Metrics.Linearized

end GeneralRelativity