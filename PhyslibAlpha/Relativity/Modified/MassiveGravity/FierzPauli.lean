/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.Relativity.Modified.MassiveGravity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Fierz–Pauli massive gravity and ghost freedom

Fierz–Pauli Lorentz-invariant quadratic mass term, Boulware–Deser ghost-free tuning `α = -1`,
and on-shell tracelessness of massive spin-2 perturbations packaged on `FierzPauliTheory`.

## i. Overview

Giving a spin-2 graviton a non-zero mass `m > 0` on a Minkowski reference background `η` requires
adding a Lorentz-invariant quadratic mass term built from `h_{ab} h^{ab}` and `h² = (η^{ab}
h_{ab})²`, where `h` is a covariant real Lorentz tensor on `SpaceTime 3`. On
`T : FierzPauliTheory`, for a generic mixing coefficient `T.α ≠ -1`, the longitudinal Stueckelberg
mode `h_{00} = ϕ''` retains a non-zero `-(m²/4)(1 + α)(ϕ'')²` mass-induced fourth-order time
derivative. Only the Fierz–Pauli tuning `T.α = -1` cancels this longitudinal ghost contribution
and forces the five healthy massive polarizations via the on-shell tracelessness constraint
`h = 0` for `m ≠ 0`.

## ii. Key results

- `FierzPauliTheory`, `FierzPauliTheory.ghostFree` : massive spin-2 theory parameterized by mass
  `m` and tuning `α`, and its ghost-free specialization `α = -1`.
- `minkowskiContractionSq`, `FierzPauliTheory.lagrangian`, `FierzPauliTheory.massTensor` : mass
  invariants and variation tensor contracted against `minkowskiTrace`.
- `FierzPauliTheory.massTensor_trace`, `FierzPauliTheory.massTensor_trace_tuned`,
  `FierzPauliTheory.longitudinal_time_ghost_free_iff`,
  `FierzPauliTheory.traceless_of_zero_trace_source` : ghost-free tuning `α = -1` and
  tracelessness.

## iii. Table of contents

- A. Fierz–Pauli mass term and ghost-free trace constraint

## iv. References

* Markus Fierz and Wolfgang Pauli, *On Relativistic Wave Equations for Particles of Arbitrary Spin
  in an Electromagnetic Field*, *Proceedings of the Royal Society of London. Series A* 173, pp.
  211-232 (1939), Sec. 2-3. [ref: FierzPauli1939]
* D. G. Boulware and S. Deser, *Can Gravitation Have a Finite Range?*, *Physical Review D* 6, pp.
  3368-3382 (1972), Sec. II. [ref: BoulwareDeser1972]
* Kurt Hinterbichler, *Theoretical Aspects of Massive Gravity*, *Reviews of Modern Physics* 84, pp.
  671-710 (2012), Sec. II-III (https://arxiv.org/pdf/1105.3735#page=4). [ref: Hinterbichler2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace MassiveGravity

open CoordinateMetric TensorSpecies Tensor
open GeneralRelativity.Modified.Common
open scoped realLorentzTensor

/-!

## A. Fierz–Pauli mass term and ghost-free trace constraint

Comparing generic quadratic mass mixings singles out `α = -1` as the unique ghost-free tuning
canceling longitudinal higher-derivative kinetic terms and enforcing vacuum tracelessness.

-/

/-- Fierz–Pauli linearized massive gravity parameterized by graviton mass `m` and mass-term
mixing parameter `α` (ghost-free at `α = -1`). -/
structure FierzPauliTheory where
  /-- Graviton mass parameter `m`. -/
  m : ℝ
  /-- Relative coefficient `α` of `(η^{ab} h_{ab})²`. -/
  α : ℝ

/-- The ghost-free Fierz–Pauli tuning `α = -1` at graviton mass `m`. -/
def FierzPauliTheory.ghostFree (m : ℝ) : FierzPauliTheory := ⟨m, -1⟩

/-- General Lorentz-invariant quadratic graviton mass Lagrangian density
`ℒ_mass(α) = -(m² / 4) (h_{ab} h^{ab} + α h²)` evaluated for a `FierzPauliTheory`. -/
noncomputable def FierzPauliTheory.lagrangian (T : FierzPauliTheory)
    (h : ℝT[3, .down, .down]) : ℝ :=
  -(T.m ^ 2 / 4) * (minkowskiContractionSq h + T.α * minkowskiTrace h ^ 2)

/-- Mass-term contribution to the linearized field equations for a `FierzPauliTheory`:
`M_{ij}(α) = (m² / 2) (h_{ij} + α η_{ij} h)`. -/
noncomputable def FierzPauliTheory.massTensor (T : FierzPauliTheory)
    (h : ℝT[3, .down, .down]) : ℝT[3, .down, .down] :=
  covTensorOfComp
    (fun μ ν => (T.m ^ 2 / 2) *
      ((Tensor.basis _).repr h ![μ, ν] + T.α * (if μ = ν then minkowskiDiag μ else 0) * minkowskiTrace h))

/-- Minkowski trace of the general mass tensor:
`η^{ij} M_{ij}(α) = (m² / 2) (1 + 4 α) h`. -/
lemma FierzPauliTheory.massTensor_trace (T : FierzPauliTheory)
    (h : ℝT[3, .down, .down]) :
    minkowskiTrace (T.massTensor h) =
      (T.m ^ 2 / 2) * (1 + 4 * T.α) * minkowskiTrace h := by
  rw [minkowskiTrace_eq_sum_diag]
  have hfac : ∀ μ : Fin 1 ⊕ Fin 3,
      minkowskiDiag μ *
        (Tensor.basis _).repr (T.massTensor h) ![μ, μ] =
      (T.m ^ 2 / 2) * (minkowskiDiag μ * (Tensor.basis _).repr h ![μ, μ])
        + (T.m ^ 2 / 2) * T.α * minkowskiTrace h
          * (minkowskiDiag μ * minkowskiDiag μ) := by
    intro μ
    simp only [FierzPauliTheory.massTensor, covTensorOfComp_basis_repr,
      Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
    ring
  simp_rw [hfac, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hh : (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * (Tensor.basis _).repr h ![μ, μ]) =
      minkowskiTrace h := by
    rw [minkowskiTrace_eq_sum_diag]
  rw [hh, sum_minkowskiDiag_sq 3]
  push_cast
  ring

/-- At the Fierz–Pauli ghost-free point `T.α = -1`, the trace of the mass tensor is
`-(3 / 2) m² h`. -/
lemma FierzPauliTheory.massTensor_trace_tuned (T : FierzPauliTheory) (hα : T.α = -1)
    (h : ℝT[3, .down, .down]) :
    minkowskiTrace (T.massTensor h) = -(3 / 2) * T.m ^ 2 * minkowskiTrace h := by
  rw [T.massTensor_trace, hα]
  ring

/-- Ghost cancellation on a longitudinal plane wave: for a 1D mode `h_{00} = ϕ''` with all other
components zero and `T.m ≠ 0`, the quadratic mass Lagrangian vanishes (eliminating the sixth
scalar ghost degree of freedom) if and only if `T.α = -1`. -/
lemma FierzPauliTheory.longitudinal_time_h_only_values (ϕdd : ℝ) :
    let h : ℝT[3, .down, .down] :=
      covTensorOfComp
        (fun μ ν => if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then ϕdd else 0)
    minkowskiTrace h = ϕdd ∧ minkowskiContractionSq h = ϕdd ^ 2 := by
  intro h
  have ht : minkowskiTrace h = ϕdd := by
    rw [minkowskiTrace_eq_sum_diag, Finset.sum_eq_single (Sum.inl 0)]
    · simp [h, minkowskiDiag]
    · intro μ _ hμ
      have hne : μ ≠ Sum.inl 0 := hμ
      simp [h, hne]
    · intro h; exact absurd (Finset.mem_univ (Sum.inl 0)) h
  have hc : minkowskiContractionSq h = ϕdd ^ 2 := by
    simp only [minkowskiContractionSq]
    rw [Finset.sum_eq_single (Sum.inl 0)]
    · rw [Finset.sum_eq_single (Sum.inl 0)]
      · simp [h, minkowskiDiag]
        ring
      · intro ν _ hν
        have hne : ν ≠ Sum.inl 0 := hν
        simp [h, hne]
      · intro h'; exact absurd (Finset.mem_univ (Sum.inl 0)) h'
    · intro μ _ hμ
      have hne : μ ≠ Sum.inl 0 := hμ
      simp [h, hne]
    · intro h'; exact absurd (Finset.mem_univ (Sum.inl 0)) h'
  exact ⟨ht, hc⟩

lemma FierzPauliTheory.longitudinal_time_ghost_free_iff (T : FierzPauliTheory)
    (hm : T.m ≠ 0) (ϕdd : ℝ) (hϕ : ϕdd ≠ 0) :
    T.lagrangian (covTensorOfComp
        (fun μ ν => if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then ϕdd else 0)) = 0 ↔ T.α = -1 := by
  have hv := FierzPauliTheory.longitudinal_time_h_only_values ϕdd
  have ht : minkowskiTrace (covTensorOfComp
      (fun μ ν => if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then ϕdd else 0)) = ϕdd := hv.1
  have hc : minkowskiContractionSq (covTensorOfComp
      (fun μ ν => if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then ϕdd else 0)) = ϕdd ^ 2 := hv.2
  simp only [FierzPauliTheory.lagrangian, hc, ht]
  constructor
  · intro h
    have hfac : -(T.m ^ 2 / 4) * ϕdd ^ 2 * (1 + T.α) = 0 := by
      calc -(T.m ^ 2 / 4) * ϕdd ^ 2 * (1 + T.α)
          = -(T.m ^ 2 / 4) * (ϕdd ^ 2 + T.α * ϕdd ^ 2) := by ring
        _ = 0 := h
    have hm2 : T.m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    have hpre : -(T.m ^ 2 / 4) * ϕdd ^ 2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hm2 (by norm_num))) (pow_ne_zero 2 hϕ)
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact False.elim (hpre h0)
    · linarith
  · intro hα
    rw [hα]
    ring

/-- On shell in vacuum (where the divergence constraint forces the trace of the mass tensor to
vanish), any non-zero Fierz–Pauli mass `T.m ≠ 0` at `T.α = -1` forces the metric perturbation to
be traceless (`h = 0`). -/
lemma FierzPauliTheory.traceless_of_zero_trace_source (T : FierzPauliTheory) (hm : T.m ≠ 0)
    (hα : T.α = -1) (h : ℝT[3, .down, .down])
    (htr : minkowskiTrace (T.massTensor h) = 0) : minkowskiTrace h = 0 := by
  rw [T.massTensor_trace_tuned hα] at htr
  have hm2 : T.m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hfac : (-(3 / 2 : ℝ) * T.m ^ 2) * minkowskiTrace h = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exfalso; apply hm2; linarith
  · exact h2

end MassiveGravity

end Modified

end GeneralRelativity
