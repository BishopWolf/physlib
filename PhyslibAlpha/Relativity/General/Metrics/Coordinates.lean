/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# The coordinates of a spacetime as smooth functions

Each coordinate of a spacetime is a continuous linear functional of the point, hence differentiable
everywhere and smooth to every order.

## i. Overview

A metric chart reads its profile and its scales through the coordinates of the point, so every
chart folder differentiates coordinate functions such as `fun y => y (Sum.inr 0)`. The coordinate
is the evaluation functional of the module `SpaceTime d`, which is a continuous linear map, so its
differentiability and its smoothness need no chart and no hypothesis.

The lemmas are stated for the evaluation at an arbitrary index `ν`, so a chart obtains the
statements about its own radial and angular coordinates by unfolding its coordinate definitions,
which are these evaluations by definition.

## ii. Key results

- `Metrics.differentiableAt_coord` : every coordinate is differentiable everywhere.
- `Metrics.contDiff_coord`, `Metrics.contDiffAt_coord` : every coordinate is smooth to every order,
  at every point.

## iii. Table of contents

- A. Differentiability of the coordinates

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace Metrics

/-!

## A. Differentiability of the coordinates

-/

/-- Every coordinate of a spacetime is differentiable everywhere. -/
lemma differentiableAt_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    DifferentiableAt ℝ (fun y : SpaceTime d => y ν) x :=
  (Lorentz.Vector.coordCLM ν).differentiableAt

/-- Every coordinate of a spacetime is smooth to every order. -/
lemma contDiff_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (n : ℕ) :
    ContDiff ℝ n (fun y : SpaceTime d => y ν) :=
  (Lorentz.Vector.coordCLM ν).contDiff

/-- Every coordinate of a spacetime is smooth to every order at every point. -/
lemma contDiffAt_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (n : ℕ) (x : SpaceTime d) :
    ContDiffAt ℝ n (fun y : SpaceTime d => y ν) x :=
  (contDiff_coord ν n).contDiffAt

end Metrics

end GeneralRelativity
