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

# Transverse-traceless gravitational waves

## i. Overview

A transverse-traceless plane gravitational wave propagating along the `+z` direction.

## ii. Key results

- `ttWave` : TT plane gravitational wave.

## iii. Table of contents

- A. Transverse-traceless waves

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

/-- Transverse-traceless plane gravitational wave propagating along the `+z` direction. -/
noncomputable def ttWave (hPlus hCross : ℝ) (f : ℝ → ℝ) : MetricPerturbation 3 where
  h x := CoordinateMetric.covTensorOfComp (fun i j =>
    let w := f (x (Sum.inl 0) - x (Sum.inr 2))
    let a := Sum.inr (0 : Fin 3)
    let b := Sum.inr (1 : Fin 3)
    if i = a ∧ j = a then hPlus * w
    else if i = b ∧ j = b then -(hPlus * w)
    else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then hCross * w
    else 0)
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro μ ν
    simp [and_comm, or_comm])

end Metrics.Linearized

end GeneralRelativity