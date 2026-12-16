/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import Mathlib.Algebra.BigOperators.Fin

/-!

# Tensor-valued Christoffel coefficients

The Christoffel coefficients of a coordinate connection packaged as a tensor-shaped
field on the current `SpaceTime 3` chart.

## i. Overview

Christoffel symbols `Γ^l_{μν}` are represented as a field in
`ℝT[3, .up, .down, .down]`, with the upper slot carrying `l` and the two lower
slots carrying `μ` and `ν`. Component access is through `christoffelComp`.

## ii. Key results

- `ChristoffelTensor` : the tensor-valued Christoffel coefficient field.
- `christoffelComp` : standard-basis component `Γ^l_{μν}`.
- `christoffelComp_zero` : components of the zero connection vanish.

## iii. Table of contents

- A. Tensor-valued Christoffel coefficients

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.3)
  (https://arxiv.org/pdf/gr-qc/9712019#page=65). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity
open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace GeneralRelativity.InitialData

/-! ## A. Tensor-valued Christoffel coefficients -/

/-- Christoffel symbols of a coordinate connection packaged in the Lorentz-tensor type
`ℝT[3, .up, .down, .down]`, with components `Γ^l_{μν}`. -/
abbrev ChristoffelTensor := ℝT[3, .up, .down, .down]

end GeneralRelativity.InitialData
