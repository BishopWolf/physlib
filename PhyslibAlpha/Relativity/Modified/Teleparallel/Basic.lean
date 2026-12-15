/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.Modified.Common.TorsionTrace
public import PhyslibAlpha.Relativity.Modified.EinsteinCartan.ModifiedTorsion
import Mathlib.Tactic.Ring

/-!

# Teleparallel gravity: Weitzenböck connection and torsion scalar

Orthonormal tetrads, curvature-free Weitzenböck affine connection, teleparallel torsion and
superpotential tensors, and quadratic torsion scalar `T`.

## i. Overview

In the Teleparallel Equivalent of General Relativity (TEGR), gravitational dynamics is formulated in
terms of an orthonormal tetrad `e^A_i` and its Weitzenböck connection `Γ^k_{ij} = e_A^k ∂_i e^A_j`
carrying torsion `T^k_{ij}` rather than curvature. Here the tetrad coframe legs and their coordinate
derivatives are upstream `Lorentz.Vector d` data, and the superpotential and torsion scalar are
built from the upstream `CoordinateMetric d` at a base point `SpaceTime d`.

## ii. Key results

- `Tetrad` : invertible Lorentz-vector tetrad frame and dual frame.
- `Tetrad.weitzenbockConnection`, `Tetrad.mul_weitzenbockConnection`,
  `Tetrad.weitzenbockTorsion`, `Tetrad.weitzenbockTorsion_eq`,
  `Tetrad.weitzenbockTorsion_antisymm` : Weitzenböck connection and torsion tensor.
- `superpotential`, `superpotential_antisymm`, `torsionScalar` : teleparallel superpotential and
  quadratic torsion scalar `T`.

## iii. Table of contents

- A. Weitzenböck connection, torsion, and superpotential

## iv. References

* Albert Einstein, *Riemann-Geometrie mit Aufrechterhaltung des Begriffes des Fernparallelismus*,
  *Sitzungsberichte der Preussischen Akademie der Wissenschaften, Physikalisch-Mathematische Klasse*
  (1928), pp. 217-221. [ref: Einstein1928]
* Kenji Hayashi and Takeshi Shirafuji, *New General Relativity*, *Physical Review D* 19, pp.
  3524-3553 (1979), Sec. II-III. [ref: HayashiShirafuji1979]
* José W. Maluf, *The Teleparallel Equivalent of General Relativity*, *Annalen der Physik* (2013),
  Sec. 2-3 (https://arxiv.org/pdf/1303.3897#page=3). [ref: Maluf2013]
* Martin Krššák and Emmanuel N. Saridakis, *The Covariant Formulation of $f(T)$ Gravity*, *Classical
  and Quantum Gravity* (2016), Sec. 2 (https://arxiv.org/pdf/1510.08432#page=3).
  [ref: KrssakSaridakis2016]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Teleparallel

open CoordinateMetric EinsteinCartan
open GeneralRelativity.Modified.Common

/-!

## A. Weitzenböck connection, torsion, and superpotential

-/

/-- An orthonormal tetrad (vielbein) frame of Lorentz vectors `e^A_i` paired with its dual frame
`e_A^i` on the upstream `(1+d)`-dimensional Lorentz index set `Fin 1 ⊕ Fin d`.

`e A` is the coframe leg with spacetime components `i`; `einv A` is the dual vector with
spacetime components `i`; the matrix inverse relations are `∑_i e^A_i e_B^i = δ^A_B` and
`∑_A e_A^i e^A_j = δ^i_j`. -/
structure Tetrad (d : ℕ) where
  /-- Coframe tetrad legs `e^A_i`. -/
  e : Fin 1 ⊕ Fin d → Lorentz.Vector d
  /-- Dual frame legs `e_A^i`. -/
  einv : Fin 1 ⊕ Fin d → Lorentz.Vector d
  /-- Left-to-right inverse relation `e * einv = 1`. -/
  inv_left : ∀ A B : Fin 1 ⊕ Fin d,
    (∑ i : Fin 1 ⊕ Fin d, e A i * einv B i) = if A = B then 1 else 0
  /-- Right-to-left inverse relation `einv * e = 1`. -/
  inv_right : ∀ i j : Fin 1 ⊕ Fin d,
    (∑ A : Fin 1 ⊕ Fin d, einv A i * e A j) = if i = j then 1 else 0

namespace Tetrad

/-- Weitzenböck affine connection `Γ^k_{ij} = ∑_A e_A^k ∂_i e^A_j` constructed from a tetrad
and coframe Lorentz-vector derivatives `∂_i e^A` whose component `j` is `∂_i e^A_j`. -/
def weitzenbockConnection {d : ℕ} (T : Tetrad d)
    (de : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Lorentz.Vector d) : AffineConnection d :=
  fun k i j => ∑ A : Fin 1 ⊕ Fin d, T.einv A k * (de i A) j

/-- Left-multiplication by the coframe recovers the tetrad derivative:
`e^A_k Γ^k_{ij} = ∂_i e^A_j`. -/
lemma mul_weitzenbockConnection {d : ℕ} (T : Tetrad d)
    (de : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Lorentz.Vector d)
    (A j i : Fin 1 ⊕ Fin d) :
    (∑ k : Fin 1 ⊕ Fin d, T.e A k * T.weitzenbockConnection de k i j) = (de i A) j := by
  simp only [weitzenbockConnection]
  have hswap : (∑ k : Fin 1 ⊕ Fin d, T.e A k *
      ∑ B : Fin 1 ⊕ Fin d, T.einv B k * (de i B) j) =
      ∑ B : Fin 1 ⊕ Fin d,
        (∑ k : Fin 1 ⊕ Fin d, T.e A k * T.einv B k) * (de i B) j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  simp [T.inv_left A]

/-- Weitzenböck torsion tensor `T^k_{ij} = Γ^k_{ij} - Γ^k_{ji}`. -/
def weitzenbockTorsion {d : ℕ} (T : Tetrad d)
    (de : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Lorentz.Vector d) : AffineConnection d :=
  torsion (T.weitzenbockConnection de)

/-- Explicit tetrad-derivative formula for the Weitzenböck torsion:
`T^k_{ij} = ∑_A e_A^k (∂_i e^A_j - ∂_j e^A_i)`. -/
lemma weitzenbockTorsion_eq {d : ℕ} (T : Tetrad d)
    (de : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Lorentz.Vector d)
    (k i j : Fin 1 ⊕ Fin d) :
    T.weitzenbockTorsion de k i j =
      ∑ A : Fin 1 ⊕ Fin d, T.einv A k * ((de i A) j - (de j A) i) := by
  simp only [weitzenbockTorsion, torsion, weitzenbockConnection, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => by ring

/-- Antisymmetry of the Weitzenböck torsion in its lower indices:
`T^k_{ij} = -T^k_{ji}`. -/
lemma weitzenbockTorsion_antisymm {d : ℕ} (T : Tetrad d)
    (de : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Lorentz.Vector d)
    (k i j : Fin 1 ⊕ Fin d) :
    T.weitzenbockTorsion de k i j = -T.weitzenbockTorsion de k j i :=
  torsion_antisymm (T.weitzenbockConnection de) k i j

end Tetrad

/-- Covariant teleparallel superpotential
`S_{k i j} = ¼ (T_{kij} + T_{jik} - T_{ijk}) + ½ (g_{ki} T^m_{jm} - g_{kj} T^m_{im})`,
antisymmetric in its last two indices `(i, j)` and contracting with torsion as
`T = S_k^{ij} T^k_{ij}`. -/
noncomputable def superpotential {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (T : AffineConnection d) : AffineConnection d :=
  fun k i j =>
    (1 / 4) *
      ((∑ p : Fin 1 ⊕ Fin d, C.gComp x k p * T p i j)
        + (∑ p : Fin 1 ⊕ Fin d, C.gComp x j p * T p i k)
        - (∑ p : Fin 1 ⊕ Fin d, C.gComp x i p * T p j k))
      + (1 / 2) *
        (C.gComp x k i * torsionTrace T j - C.gComp x k j * torsionTrace T i)

/-- Antisymmetry of the teleparallel superpotential in its last two indices `(i, j)` whenever
`T` is antisymmetric in its lower indices. -/
lemma superpotential_antisymm {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (T : AffineConnection d) (hT : ∀ k i j, T k i j = -T k j i)
    (k i j : Fin 1 ⊕ Fin d) :
    superpotential C x T k i j = -superpotential C x T k j i := by
  simp only [superpotential]
  have hsum : (∑ p : Fin 1 ⊕ Fin d, C.gComp x k p * T p i j) =
      -(∑ p : Fin 1 ⊕ Fin d, C.gComp x k p * T p j i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => by rw [hT p i j]; ring
  rw [hsum]
  ring

/-- Quadratic teleparallel torsion scalar `T = ∑_{k,i,j} S_k^{ij} T^k_{ij}` formed by
contracting the superpotential with the torsion tensor. -/
noncomputable def torsionScalar {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (T : AffineConnection d) : ℝ :=
  ∑ k : Fin 1 ⊕ Fin d, ∑ p : Fin 1 ⊕ Fin d,
    ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
      C.ginvComp x k p * superpotential C x T p i j *
        (∑ q : Fin 1 ⊕ Fin d, ∑ r : Fin 1 ⊕ Fin d,
          C.ginvComp x i q * C.ginvComp x j r *
            (∑ s : Fin 1 ⊕ Fin d, C.gComp x k s * T s q r))

end Teleparallel

end Modified

end GeneralRelativity
