/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.Modified.Common.TorsionTrace
public import PhyslibAlpha.Relativity.Modified.EinsteinCartan.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!

# Modified torsion and Cartan spin-torsion inversion

The modified torsion tensor and Cartan's algebraic spin-torsion equation in four dimensions.

## i. Overview

Write `T^k_{ij}` for the torsion on the upstream four-dimensional Lorentz index set
`Fin 1 ⊕ Fin 3` and `T_i = T^m_{im}` for its trace, the shared `torsionTrace` from
`Modified/Common/TorsionTrace`. The modified torsion
`S^k_{ij} = T^k_{ij} + δ^k_i T_j - δ^k_j T_i` is the combination that appears in the Palatini
variation. In four dimensions Cartan's equation `S^k_{ij} = κ spin^k_{ij}` is algebraically
invertible, and vanishing spin implies vanishing torsion.

## ii. Key results

- `modifiedTorsion` : the modified torsion built from the shared `torsionTrace`.
- `invertModifiedTorsion`, `cartan_algebraic_inversion` : 4D algebraic inversion.
- `cartan_vacuum_torsion_zero` : spinless vacuum has zero torsion.

## iii. Table of contents

- A. Cartan algebraic spin-torsion inversion in four dimensions

## iv. References

* Élie Cartan, *Sur une généralisation de la notion de courbure de Riemann et les espaces à
  torsion*, *Comptes Rendus de l'Académie des Sciences (Paris)* 174, pp. 593-595 (1922).
  [ref: Cartan1922]
* Friedrich W. Hehl et al., *General Relativity with Spin and Torsion: Foundations and Prospects*,
  *Reviews of Modern Physics* 48, pp. 393-416 (1976), Sec. II. [ref: Hehl1976]
* I. L. Shapiro, *Physical Aspects of the Space-Time Torsion*, *Physics Reports* 357, pp. 113-213
  (2002), Sec. 2 (https://arxiv.org/pdf/hep-th/0103093#page=4). [ref: Shapiro2002torsion]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace EinsteinCartan

open GeneralRelativity.Modified.Common

/-!

## A. Cartan algebraic spin-torsion inversion in four dimensions

-/

/-- Modified torsion tensor entering the 4D Palatini variation of Einstein–Cartan theory:
`S^k_{ij} = T^k_{ij} + δ^k_i T_j - δ^k_j T_i`, with `T_i = T^m_{im}` the torsion trace. -/
def modifiedTorsion (T : AffineConnection 3) : AffineConnection 3 :=
  fun k i j => T k i j
    + (if k = i then torsionTrace T j else 0)
    - (if k = j then torsionTrace T i else 0)

private lemma sum_four_sumType (f : Fin 1 ⊕ Fin 3 → ℝ) :
    (∑ m : Fin 1 ⊕ Fin 3, f m) =
      f (Sum.inl 0) + (f (Sum.inr 0) + (f (Sum.inr 1) + f (Sum.inr 2))) := by
  rw [Fintype.sum_sum_type]
  simp [Fin.sum_univ_three]
  ring

/-- Antisymmetry of `modifiedTorsion` in its lower indices when `T` is antisymmetric. -/
lemma modifiedTorsion_antisymm (T : AffineConnection 3)
    (hT : ∀ k i j, T k i j = -T k j i) (k i j : Fin 1 ⊕ Fin 3) :
    modifiedTorsion T k i j = -modifiedTorsion T k j i := by
  simp only [modifiedTorsion, hT k i j]
  ring

/-- In four dimensions, contracting the modified torsion gives `-2` times the torsion trace:
`∑ k, S^k_{ik} = -2 T_i`. -/
lemma torsionTrace_modifiedTorsion (T : AffineConnection 3)
    (i : Fin 1 ⊕ Fin 3) :
    torsionTrace (modifiedTorsion T) i = -2 * torsionTrace T i := by
  simp only [torsionTrace, modifiedTorsion, sum_four_sumType]
  rcases i with i | j
  · fin_cases i
    simp [Fin.sum_univ_three]
    ring
  · fin_cases j <;> simp <;> ring

/-- Recovers the torsion `T` from the Palatini source `S = κ spin` in four dimensions, by
`T^k_{ij} = S^k_{ij} + ½ (δ^k_i S_j - δ^k_j S_i)` with `S_i = S^m_{im}`; this inverts
`modifiedTorsion`, that is, the algebraic spin-torsion field equation of Einstein–Cartan theory. -/
noncomputable def invertModifiedTorsion (S : AffineConnection 3) : AffineConnection 3 :=
  fun k i j => S k i j
    + (1 / 2) * ((if k = i then torsionTrace S j else 0)
      - (if k = j then torsionTrace S i else 0))

private lemma sum_four_sumType_eq (f : Fin 1 ⊕ Fin 3 → ℝ) :
    (∑ m : Fin 1 ⊕ Fin 3, f m) =
      f (Sum.inl 0) + f (Sum.inr 0) + f (Sum.inr 1) + f (Sum.inr 2) := by
  rw [Fintype.sum_sum_type]
  simp [Fin.sum_univ_three]
  ring

/-- Applying `invertModifiedTorsion` to `modifiedTorsion T` recovers `T` identically. -/
lemma invertModifiedTorsion_modifiedTorsion (T : AffineConnection 3) :
    invertModifiedTorsion (modifiedTorsion T) = T := by
  ext k i j
  simp only [invertModifiedTorsion, torsionTrace_modifiedTorsion, modifiedTorsion]
  split_ifs <;> ring

/-- Applying `modifiedTorsion` to `invertModifiedTorsion S` recovers `S` identically. -/
lemma modifiedTorsion_invertModifiedTorsion (S : AffineConnection 3) :
    modifiedTorsion (invertModifiedTorsion S) = S := by
  have htr : ∀ j : Fin 1 ⊕ Fin 3,
      torsionTrace (invertModifiedTorsion S) j = -(1 / 2) * torsionTrace S j := by
    intro j
    simp only [torsionTrace, invertModifiedTorsion, sum_four_sumType]
    rcases j with j | l
    · fin_cases j
      simp [Fin.sum_univ_three]
      ring
    · fin_cases l <;> simp <;> ring
  ext k i j
  simp only [modifiedTorsion, htr, invertModifiedTorsion]
  split_ifs <;> ring

/-- Cartan's algebraic spin-torsion field equation `S^k_{ij} = κ spin^k_{ij}` uniquely determines
spacetime torsion linearly in the spin density. -/
lemma cartan_algebraic_inversion (κ : ℝ) (T spin : AffineConnection 3)
    (hcartan : ∀ k i j, modifiedTorsion T k i j = κ * spin k i j)
    (k i j : Fin 1 ⊕ Fin 3) :
    T k i j = κ * invertModifiedTorsion spin k i j := by
  have htr : torsionTrace (modifiedTorsion T) = fun m => κ * torsionTrace spin m := by
    ext m
    simp only [torsionTrace, hcartan]
    rw [Finset.mul_sum]
  have hinv := congrFun (congrFun (congrFun (invertModifiedTorsion_modifiedTorsion T) k) i) j
  rw [← hinv]
  simp only [invertModifiedTorsion, hcartan, htr]
  split_ifs <;> ring

/-- In spinless vacuum (`spin = 0`), Cartan's field equation forces torsion to vanish identically,
reducing Einstein–Cartan theory to torsion-free General Relativity. -/
lemma cartan_vacuum_torsion_zero (κ : ℝ) (T spin : AffineConnection 3)
    (hcartan : ∀ k i j, modifiedTorsion T k i j = κ * spin k i j)
    (hvac : ∀ k i j, spin k i j = 0) : T = 0 := by
  ext k i j
  rw [cartan_algebraic_inversion κ T spin hcartan k i j]
  simp [invertModifiedTorsion, torsionTrace, hvac]

end EinsteinCartan

end Modified

end GeneralRelativity
