/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinCurv
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.MinkowskiDalembertian
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# Lorenz gauge

## i. Overview

Lorenz (harmonic/de Donder) gauge divergence and condition.

## ii. Key results

- `lorenzDivergence`, `IsLorenzGauge` : Lorenz gauge data.

## iii. Table of contents

- A. Lorenz gauge

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

variable {d : ℕ}

/-- Lorenz gauge divergence vector. -/
noncomputable def lorenzDivergence (P : MetricPerturbation d) (x : SpaceTime d)
    (j : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ k : Fin 1 ⊕ Fin d,
    (CoordinateMetric.minkowski d).ginvComp x k k *
      ∂_ k (fun z => (P.traceReversed).hComp z k j) x

/-- Lorenz gauge condition. -/
def IsLorenzGauge (P : MetricPerturbation d) (x : SpaceTime d) (j : Fin 1 ⊕ Fin d) : Prop :=
  lorenzDivergence P x j = 0

end Metrics.Linearized

end GeneralRelativity