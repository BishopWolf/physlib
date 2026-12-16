/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import Mathlib.Algebra.BigOperators.Fin

/-!

# Levi-Civita covariant derivative of a rank-2 tensor

The spacetime Levi-Civita covariant derivative of a rank-2 covariant Lorentz tensor from
Christoffel symbols.

## i. Overview

For a rank-2 tensor field `K : SpaceTime 3 → ℝT[3, .down, .down]`, the connection is a
time-indexed tensor-valued field `Γ : SpaceTime 3 → ChristoffelTensor` with
`ChristoffelTensor := ℝT[3, .up, .down, .down]`, and the partial derivative field is
`dK : SpaceTime 3 → ℝT[3, .down, .down, .down]`. The Levi-Civita covariant derivative is
`∇_μ K_{ij} = ∂_μ K_{ij} - Γ^l_{μi} K_{lj} - Γ^l_{μj} K_{il}`, a `(0, 2)` tensor with values
in `ℝT[3, .down, .down]`; indices are those of the Lorentz tensor species.

## ii. Key results

- `ChristoffelTensor`, `christoffelComp` : tensor-valued Christoffel coefficient field and
  its standard-basis components.
- `tensorDerivComp`, `derivTensorSlice` : standard-basis components and index slice of a
  time-indexed rank-3 derivative tensor field.
- `InitialData.covariantDerivTensor2` : covariant derivative of a rank-2 tensor field.
- `InitialData.covariantDerivTensor2_eq_of_zero` : reduction to partial derivatives when the
  connection vanishes.

## iii. Table of contents

- A. Covariant derivative of a rank-2 tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.3)
  (https://arxiv.org/pdf/gr-qc/9712019#page=65). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity
open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace GeneralRelativity.InitialData

/-!

## A. Covariant derivative of a rank-2 tensor

The connection acts on each tensor index with the corresponding Christoffel symbol.

-/

/-- Christoffel symbols of a coordinate connection packaged in the Lorentz-tensor type
`ℝT[3, .up, .down, .down]`, with components `Γ^l_{μν}`. -/
abbrev ChristoffelTensor := ℝT[3, .up, .down, .down]

/-- Standard-basis component `Γ^l_{μν}` of a `ChristoffelTensor`. -/
noncomputable def christoffelComp (Γ : ChristoffelTensor)
    (l μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (Tensor.basis (S := realLorentzTensor 3) ![.up, .down, .down]).repr Γ ![l, μ, ν]

@[simp] lemma christoffelComp_zero (l μ ν : Fin 1 ⊕ Fin 3) :
    christoffelComp 0 l μ ν = 0 := by
  simp [christoffelComp]

/-- Standard-basis component `∂_μ K_{ij}` of a rank-3 derivative tensor. -/
noncomputable def tensorDerivComp (T : ℝT[3, .down, .down, .down])
    (μ i j : Fin 1 ⊕ Fin 3) : ℝ :=
  (Tensor.basis (S := realLorentzTensor 3) ![.down, .down, .down]).repr T ![μ, i, j]

@[simp] lemma tensorDerivComp_zero (μ i j : Fin 1 ⊕ Fin 3) :
    tensorDerivComp 0 μ i j = 0 := by
  simp [tensorDerivComp]

/-- Slice of a rank-3 derivative tensor at a fixed derivative index `μ`, as a `(0, 2)`
tensor. -/
noncomputable def derivTensorSlice (T : ℝT[3, .down, .down, .down])
    (μ : Fin 1 ⊕ Fin 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp fun i j => tensorDerivComp T μ i j

/-- Spacetime Levi-Civita covariant derivative of a rank-2 covariant tensor field `K`:
`∇_μ K_{ij} = ∂_μ K_{ij} - Γ^l_{μi} K_{lj} - Γ^l_{μj} K_{il}`. The result at `(x, μ)` is a
`(0, 2)` Lorentz tensor in `ℝT[3, .down, .down]`. -/
noncomputable def covariantDerivTensor2
    (Γ : SpaceTime 3 → ChristoffelTensor)
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (K : SpaceTime 3 → ℝT[3, .down, .down])
    (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp fun i j =>
    tensorDerivComp (dK x) μ i j
      - (∑ l : Fin 1 ⊕ Fin 3, christoffelComp (Γ x) l μ i *
          (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr (K x) ![l, j])
      - (∑ l : Fin 1 ⊕ Fin 3, christoffelComp (Γ x) l μ j *
          (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr (K x) ![i, l])

/-- In locally flat / normal coordinates where the spacetime Christoffel symbols vanish
(`Γ = 0`), `covariantDerivTensor2` reduces to the partial derivative tensor slice. -/
lemma covariantDerivTensor2_eq_of_zero
    (dK : SpaceTime 3 → ℝT[3, .down, .down, .down])
    (K : SpaceTime 3 → ℝT[3, .down, .down])
    (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) :
    covariantDerivTensor2 0 dK K μ x = derivTensorSlice (dK x) μ := by
  simp [covariantDerivTensor2, christoffelComp_zero, derivTensorSlice]

end GeneralRelativity.InitialData
