/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.Modified.Teleparallel.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import Physlib.Cosmology.FLRW.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# Flat FLRW teleparallel torsion

Diagonal comoving flat FLRW tetrad, Weitzenböck Hubble connection, torsion scalar `T = 6 H²`,
and the boundary equivalence `R_LC = -T + B` on upstream `SpaceTime 3`.

## i. Overview

On a spatially flat FLRW cosmology with diagonal tetrad `e^A_i = diag(1, a(t), a(t), a(t))`, the
teleparallel Weitzenböck connection gives the Hubble parameter `H = a'/a`, and the teleparallel
torsion scalar is `T = 6 H²`. The flat FLRW coordinate metric `diag(-1, a², a², a²)` and its
Levi-Civita scalar curvature satisfy `R_LC = -T + B`, the teleparallel equivalent of general
relativity.

## ii. Key results

- `flrwTetrad`, `flrwTetradInv`, `flrwTetradFrame` : diagonal flat FLRW comoving tetrad as a
  `Tetrad 3` of upstream Lorentz vectors.
- `flrwTetradDeriv` : explicit coframe Lorentz-vector derivative.
- `flrwWeitzenbock_hubble` : spatial Weitzenböck connection equals the Hubble parameter `a'/a`.
- `torsionScalar_flrw_eq_flrwTorsionScalar` : general torsion scalar equals `flrwTorsionScalar`.
- `flrwCoordinateMetric`, `ricciScalar_flrw_flat_eq_neg_torsion_add_boundary` : flat FLRW metric
  and the exact equivalence `R_LC = -T + B`.
- `flrwTorsionScalar_ofCosmology` : identification with `6 H²` for `Cosmology.FLRW`.

## iii. Table of contents

- A. Flat FLRW teleparallel cosmology
- B. Flat FLRW coordinate metric and curvature

## iv. References

* Albert Einstein, *Riemann-Geometrie mit Aufrechterhaltung des Begriffes des Fernparallelismus*,
  *Sitzungsberichte der Preussischen Akademie der Wissenschaften, Physikalisch-Mathematische Klasse*
  (1928), pp. 217-221. [ref: Einstein1928]
* Kenji Hayashi and Takeshi Shirafuji, *New General Relativity*, *Physical Review D* 19, pp.
  3524-3553 (1979), Sec. II-III. [ref: HayashiShirafuji1979]
* José W. Maluf, *The Teleparallel Equivalent of General Relativity*, *Annalen der Physik* (2013),
  Sec. 2-3 (https://arxiv.org/pdf/1303.3897#page=3). [ref: Maluf2013]
* Martin Krššák and Emmanuel N. Saridakis, *The Covariant Formulation of $f(T)$ Gravity*, *Classical
  and Quantum Gravity* (2016), Sec. 3 (https://arxiv.org/pdf/1510.08432#page=6).
  [ref: KrssakSaridakis2016]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Teleparallel

open EinsteinCartan CoordinateMetric SpaceTime
open GeneralRelativity.Modified.Common
open scoped SpaceTime

/-!

## A. Flat FLRW teleparallel cosmology

-/

/-- Time coordinate of a base point in `SpaceTime 3`. -/
noncomputable def flrwTime (x : SpaceTime 3) : ℝ := x (Sum.inl 0)

/-- Coframe leg `e^A = diag(1, a, a, a)^A` as an upstream Lorentz vector: each basis vector is
rescaled by `1` on the time leg and by `a(t)` on the spatial legs. -/
noncomputable def flrwTetrad (a : ℝ → ℝ) (x : SpaceTime 3) :
    Fin 1 ⊕ Fin 3 → Lorentz.Vector 3 :=
  fun A => (if A = Sum.inl 0 then (1 : ℝ) else a (flrwTime x)) •
    Lorentz.Vector.basis A

/-- Dual frame leg `e_A = diag(1, a⁻¹, a⁻¹, a⁻¹)_A` as an upstream Lorentz vector. -/
noncomputable def flrwTetradInv (a : ℝ → ℝ) (x : SpaceTime 3) :
    Fin 1 ⊕ Fin 3 → Lorentz.Vector 3 :=
  fun A => (if A = Sum.inl 0 then (1 : ℝ) else (a (flrwTime x))⁻¹) •
    Lorentz.Vector.basis A

/-- Components of the flat FLRW coframe leg. -/
lemma flrwTetrad_apply (a : ℝ → ℝ) (x : SpaceTime 3) (A i : Fin 1 ⊕ Fin 3) :
    flrwTetrad a x A i =
      if A = Sum.inl 0 then (if A = i then 1 else 0)
      else a (flrwTime x) * (if A = i then 1 else 0) := by
  simp only [flrwTetrad, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
  split_ifs <;> simp

/-- Components of the flat FLRW dual frame leg. -/
lemma flrwTetradInv_apply (a : ℝ → ℝ) (x : SpaceTime 3) (A i : Fin 1 ⊕ Fin 3) :
    flrwTetradInv a x A i =
      if A = Sum.inl 0 then (if A = i then 1 else 0)
      else (a (flrwTime x))⁻¹ * (if A = i then 1 else 0) := by
  simp only [flrwTetradInv, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
  split_ifs <;> simp

/-- Inverse-to-coframe orthonormality of the flat FLRW tetrad:
`∑_i e^A_i e_B^i = δ^A_B` when `a(t) ≠ 0`. -/
lemma flrwTetrad_inv_left (a : ℝ → ℝ) (x : SpaceTime 3) (ha : a (flrwTime x) ≠ 0)
    (A B : Fin 1 ⊕ Fin 3) :
    (∑ i : Fin 1 ⊕ Fin 3,
      flrwTetrad a x A i * flrwTetradInv a x B i) = if A = B then 1 else 0 := by
  by_cases hAB : A = B
  · rw [if_pos hAB]
    subst B
    rw [Finset.sum_eq_single A]
    · simp only [flrwTetrad_apply, flrwTetradInv_apply, Finset.mem_univ, if_true,
        eq_self_iff_true, ite_true]
      by_cases hA : A = Sum.inl 0
      · simp [hA]
      · simp [hA, mul_inv_cancel₀ ha]
    · intro i _ hi
      simp only [flrwTetrad_apply, flrwTetradInv_apply]
      have hAi : ¬ A = i := fun h => hi (h.symm)
      simp [hAi]
    · intro h; exact absurd (Finset.mem_univ A) h
  · rw [if_neg hAB]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hAi : A = i
    · subst i
      have hBA : ¬ B = A := fun h => hAB h.symm
      simp [flrwTetrad_apply, flrwTetradInv_apply, hBA]
    · simp [flrwTetrad_apply, hAi]

/-- Coframe-to-inverse orthonormality of the flat FLRW tetrad:
`∑_A e_A^i e^A_j = δ^i_j` when `a(t) ≠ 0`. -/
lemma flrwTetrad_inv_right (a : ℝ → ℝ) (x : SpaceTime 3) (ha : a (flrwTime x) ≠ 0)
    (i j : Fin 1 ⊕ Fin 3) :
    (∑ A : Fin 1 ⊕ Fin 3,
      flrwTetradInv a x A i * flrwTetrad a x A j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    subst j
    rw [Finset.sum_eq_single i]
    · simp only [flrwTetrad_apply, flrwTetradInv_apply, Finset.mem_univ, if_true,
        eq_self_iff_true, ite_true]
      by_cases hi : i = Sum.inl 0
      · simp [hi]
      · simp [hi, inv_mul_cancel₀ ha]
    · intro A _ hAi
      simp only [flrwTetrad_apply, flrwTetradInv_apply]
      have hAi' : ¬ A = i := hAi
      simp [hAi']
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hAj : A = j
    · subst A
      have hji : ¬ j = i := fun h => hij h.symm
      simp [flrwTetrad_apply, flrwTetradInv_apply, hji]
    · simp [flrwTetrad_apply, hAj]

/-- The diagonal flat FLRW comoving frame as an upstream `Tetrad 3` when `a(t) ≠ 0`. -/
noncomputable def flrwTetradFrame (a : ℝ → ℝ) (x : SpaceTime 3) (ha : a (flrwTime x) ≠ 0) :
    Tetrad 3 where
  e := flrwTetrad a x
  einv := flrwTetradInv a x
  inv_left := flrwTetrad_inv_left a x ha
  inv_right := flrwTetrad_inv_right a x ha

/-- Coordinate derivatives `∂_u e^A_j` of the flat FLRW comoving tetrad as upstream Lorentz
vectors: only the time derivative of a spatial leg is nonzero, equal to `a'(t)` along that leg. -/
noncomputable def flrwTetradDeriv (a : ℝ → ℝ) (x : SpaceTime 3) :
    Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → Lorentz.Vector 3 :=
  fun u A => match A with
    | Sum.inl _ => 0
    | Sum.inr i =>
        if u = Sum.inl 0 then deriv a (flrwTime x) • Lorentz.Vector.basis (Sum.inr i) else 0

/-- Spatial Weitzenböck connection component equals the Hubble parameter
`Γ^i_{0 i} = H = a'(t) / a(t)` on a flat FLRW background, computed from the upstream
Lorentz-vector tetrad frame. -/
lemma flrwWeitzenbock_hubble (a : ℝ → ℝ) (x : SpaceTime 3) (ha : a (flrwTime x) ≠ 0)
    (k : Fin 1 ⊕ Fin 3) (hk : k ≠ Sum.inl 0) :
    (flrwTetradFrame a x ha).weitzenbockConnection (flrwTetradDeriv a x) k (Sum.inl 0) k =
      deriv a (flrwTime x) / a (flrwTime x) := by
  rcases k with t | i
  · fin_cases t
    exact False.elim (hk rfl)
  · simp only [Tetrad.weitzenbockConnection, flrwTetradFrame]
    rw [Finset.sum_eq_single (Sum.inr i)]
    · simp [flrwTetradDeriv, flrwTetradInv_apply, Lorentz.Vector.apply_smul,
        Lorentz.Vector.basis_apply]
      field_simp [ha]
    · intro A _ hA
      rcases A with A | j
      · simp [flrwTetradDeriv]
      · have hj : ¬ j = i := by
          intro h; apply hA; subst h; rfl
        have hne : (Sum.inr j : Fin 1 ⊕ Fin 3) ≠ Sum.inr i := by
          intro h; exact hj (Sum.inr.inj h)
        simp [flrwTetradDeriv, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply, hne]
    · intro h; exact absurd (Finset.mem_univ (Sum.inr i)) h

/-- Flat FLRW teleparallel torsion scalar `T = 6 H² = 6 (a'(t) / a(t))²`. -/
noncomputable def flrwTorsionScalar (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  6 * (deriv a t / a t) ^ 2

/-- Flat FLRW teleparallel total-divergence boundary term
`B = (2 / a³) ∂_t (3 a² a') = 6 (a'' / a + 2 (a' / a)²)`. -/
noncomputable def flrwBoundaryTerm (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  6 * (deriv (deriv a) t / a t + 2 * (deriv a t / a t) ^ 2)

/-!

## B. Flat FLRW coordinate metric and curvature

The flat FLRW coordinate metric `diag(-1, a(t)², a(t)², a(t)²)` in Cartesian comoving coordinates
on `SpaceTime 3` has diagonal inverse `diag(-1, a(t)⁻², a(t)⁻², a(t)⁻²)` and only time-dependent
Christoffel symbols. Its scalar curvature is `6 (a''/a + (a'/a)²)`, which is exactly
`-T + B` for the teleparallel torsion scalar `T = 6 H²` and boundary term `B`.

-/

/-- Covariant components of the flat FLRW metric `diag(-1, a², a², a²)`. -/
noncomputable def flrwMetricComp (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 3 => (a (flrwTime x)) ^ 2) μ
  else 0

/-- Contravariant components of the flat FLRW inverse metric `diag(-1, a⁻², a⁻², a⁻²)`. -/
noncomputable def flrwMetricInvComp (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 3 => ((a (flrwTime x)) ^ 2)⁻¹) μ
  else 0

/-- The regular chart of the flat FLRW metric, where `a(t) ≠ 0`. -/
def flrwMetricRegular (a : ℝ → ℝ) : Set (SpaceTime 3) :=
  {x | a (flrwTime x) ≠ 0}

/-- Symmetry of the flat FLRW metric components. -/
lemma flrwMetricComp_symm (a : ℝ → ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    flrwMetricComp a x μ ν = flrwMetricComp a x ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [flrwMetricComp, flrwMetricComp, if_neg h, if_neg (Ne.symm h)]

/-- The flat FLRW inverse metric components are symmetric. -/
lemma flrwMetricInvComp_symm (a : ℝ → ℝ) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    flrwMetricInvComp a x μ ν = flrwMetricInvComp a x ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [flrwMetricInvComp, flrwMetricInvComp, if_neg h, if_neg (Ne.symm h)]

@[simp] lemma flrwMetricComp_time (a : ℝ → ℝ) (x : SpaceTime 3) (i : Fin 1) :
    flrwMetricComp a x (Sum.inl i) (Sum.inl i) = -1 := by
  simp [flrwMetricComp]

@[simp] lemma flrwMetricComp_space (a : ℝ → ℝ) (x : SpaceTime 3) (i : Fin 3) :
    flrwMetricComp a x (Sum.inr i) (Sum.inr i) = (a (flrwTime x)) ^ 2 := by
  simp [flrwMetricComp]

@[simp] lemma flrwMetricComp_off (a : ℝ → ℝ) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : flrwMetricComp a x μ ν = 0 := by
  simp [flrwMetricComp, h]

@[simp] lemma flrwMetricInvComp_time (a : ℝ → ℝ) (x : SpaceTime 3) (i : Fin 1) :
    flrwMetricInvComp a x (Sum.inl i) (Sum.inl i) = -1 := by
  simp [flrwMetricInvComp]

@[simp] lemma flrwMetricInvComp_space (a : ℝ → ℝ) (x : SpaceTime 3) (i : Fin 3) :
    flrwMetricInvComp a x (Sum.inr i) (Sum.inr i) = ((a (flrwTime x)) ^ 2)⁻¹ := by
  simp [flrwMetricInvComp]

@[simp] lemma flrwMetricInvComp_off (a : ℝ → ℝ) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : flrwMetricInvComp a x μ ν = 0 := by
  simp [flrwMetricInvComp, h]

/-- On the regular chart, the flat FLRW metric and its inverse contract to the Kronecker delta. -/
lemma flrwMetric_contract (a : ℝ → ℝ) (x : SpaceTime 3) (ha : a (flrwTime x) ≠ 0)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3,
      flrwMetricComp a x μ ρ * flrwMetricInvComp a x ρ ν) = if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single μ]
    · rcases μ with i | i
      · simp
      · simp only [flrwMetricComp_space, flrwMetricInvComp_space]
        exact mul_inv_cancel₀ (pow_ne_zero 2 ha)
    · intro ρ _ hρ
      rw [flrwMetricComp_off a x (fun hh => hρ hh.symm), zero_mul]
    · intro hmem
      simp at hmem
  · rw [if_neg h, Finset.sum_eq_zero]
    intro ρ _
    by_cases h1 : μ = ρ
    · subst h1
      rw [flrwMetricInvComp_off a x h, mul_zero]
    · rw [flrwMetricComp_off a x h1, zero_mul]

/-- The flat FLRW coordinate metric on the chart where `a(t) ≠ 0`. -/
noncomputable def flrwCoordinateMetric (a : ℝ → ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (flrwMetricComp a) (flrwMetricInvComp a)
    (flrwMetricRegular a) (fun x μ ν => flrwMetricComp_symm a x μ ν)
    (fun x hx μ ν => flrwMetric_contract a x hx μ ν)

@[simp] lemma flrwCoordinateMetric_domain (a : ℝ → ℝ) :
    (flrwCoordinateMetric a).domain = flrwMetricRegular a := rfl

@[simp] lemma flrwCoordinateMetric_gComp (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (flrwCoordinateMetric a).gComp x μ ν = flrwMetricComp a x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

@[simp] lemma flrwCoordinateMetric_ginvComp (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (flrwCoordinateMetric a).ginvComp x μ ν = flrwMetricInvComp a x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

/-- Derivative along a spacetime coordinate of a profile depending only on FLRW time `t`. -/
private lemma deriv_flrw_profile (f : ℝ → ℝ) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ f (flrwTime x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => f (flrwTime y)) x =
      deriv f (flrwTime x) * (if μ = Sum.inl 0 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord f (deriv f (flrwTime x)) (Sum.inl 0) x
    hf.hasDerivAt μ
  simpa [flrwTime] using h

/-- Coordinate derivatives of the time-time metric component vanish. -/
@[simp] lemma deriv_flrwMetricComp_time (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) (i j : Fin 1) :
    ∂_ μ (fun y => flrwMetricComp a y (Sum.inl i) (Sum.inl j)) x = 0 := by
  have hc : (fun y : SpaceTime 3 => flrwMetricComp a y (Sum.inl i) (Sum.inl j)) =
      fun _ => (-1 : ℝ) := by
    funext y
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [flrwMetricComp]
  rw [hc, SpaceTime.deriv_const_at]

/-- Coordinate derivatives of off-diagonal time-space metric components vanish. -/
@[simp] lemma deriv_flrwMetricComp_time_space (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) (i : Fin 1) (j : Fin 3) :
    ∂_ μ (fun y => flrwMetricComp a y (Sum.inl i) (Sum.inr j)) x = 0 := by
  have hc : (fun y : SpaceTime 3 => flrwMetricComp a y (Sum.inl i) (Sum.inr j)) = fun _ => 0 := by
    funext y
    simp [flrwMetricComp]
  rw [hc, SpaceTime.deriv_const_at]

/-- Coordinate derivatives of off-diagonal space-time metric components vanish. -/
@[simp] lemma deriv_flrwMetricComp_space_time (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) (i : Fin 3) (j : Fin 1) :
    ∂_ μ (fun y => flrwMetricComp a y (Sum.inr i) (Sum.inl j)) x = 0 := by
  have hc : (fun y : SpaceTime 3 => flrwMetricComp a y (Sum.inr i) (Sum.inl j)) = fun _ => 0 := by
    funext y
    simp [flrwMetricComp]
  rw [hc, SpaceTime.deriv_const_at]

/-- Coordinate derivatives of the spatial metric components.
`g_{ij} = δ_{ij} a(t)²` differentiates to `2 a a' δ_{ij}` along the time coordinate and vanishes
spatially. -/
@[simp] lemma deriv_flrwMetricComp_space (a : ℝ → ℝ) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) (i j : Fin 3)
    (hd : DifferentiableAt ℝ a (flrwTime x)) :
    ∂_ μ (fun y => flrwMetricComp a y (Sum.inr i) (Sum.inr j)) x =
      (if i = j then 2 * a (flrwTime x) * deriv a (flrwTime x) else 0) *
        (if μ = Sum.inl 0 then 1 else 0) := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun y : SpaceTime 3 => flrwMetricComp a y (Sum.inr i) (Sum.inr i)) =
        fun y => (fun s : ℝ => (a s) ^ 2) (flrwTime y) := by
      funext y
      simp [flrwMetricComp]
    rw [hfun, deriv_flrw_profile (fun s : ℝ => (a s) ^ 2) x
      (hd.hasDerivAt.pow 2).differentiableAt μ]
    have hderiv : deriv (fun s : ℝ => (a s) ^ 2) (flrwTime x) =
        2 * a (flrwTime x) * deriv a (flrwTime x) := by
      change deriv (a ^ 2) (flrwTime x) = _
      simpa using (hd.hasDerivAt.pow 2).deriv
    rw [if_pos rfl, hderiv]
  · have hzero : (fun y : SpaceTime 3 => flrwMetricComp a y (Sum.inr i) (Sum.inr j)) =
        fun _ => 0 := by
      funext y
      simp [flrwMetricComp, hij]
    rw [if_neg hij, zero_mul, hzero, SpaceTime.deriv_const_at]

/-- Closed-form flat FLRW Christoffel symbols `Γ^k_{ij}`. -/
noncomputable def flrwChristoffel (a : ℝ → ℝ) (x : SpaceTime 3)
    (k i j : Fin 1 ⊕ Fin 3) : ℝ :=
  if k = Sum.inl 0 then
    (if i = j ∧ i ≠ Sum.inl 0 then a (flrwTime x) * deriv a (flrwTime x) else 0)
  else
    (if (i = Sum.inl 0 ∧ j = k) ∨ (i = k ∧ j = Sum.inl 0) then
      deriv a (flrwTime x) / a (flrwTime x) else 0)

/-- The coordinate-metric Christoffel symbols of the flat FLRW metric agree with
`flrwChristoffel`. -/
lemma flrwChristoffel_eq (a : ℝ → ℝ) {x : SpaceTime 3} (ha : a (flrwTime x) ≠ 0)
    (hd : DifferentiableAt ℝ a (flrwTime x)) (k i j : Fin 1 ⊕ Fin 3) :
    (flrwCoordinateMetric a).christoffel x k i j = flrwChristoffel a x k i j := by
  rcases k with k0 | k3
  · have hk0 : k0 = 0 := Subsingleton.elim k0 0
    subst hk0
    rw [CoordinateMetric.christoffel_diag _ x (Sum.inl 0) i j fun l hl => by
      rw [flrwCoordinateMetric_ginvComp]
      exact flrwMetricInvComp_off a x (Ne.symm hl)]
    simp only [flrwCoordinateMetric_ginvComp, flrwMetricInvComp_time,
      flrwCoordinateMetric_gComp]
    fin_cases i <;> fin_cases j <;>
      simp only [deriv_flrwMetricComp_time, deriv_flrwMetricComp_time_space,
        deriv_flrwMetricComp_space_time, deriv_flrwMetricComp_space a x _ _ _ hd]
    all_goals
      simp [flrwChristoffel]
      try field_simp [ha]
      try ring
  · rw [CoordinateMetric.christoffel_diag _ x (Sum.inr k3) i j fun l hl => by
      rw [flrwCoordinateMetric_ginvComp]
      exact flrwMetricInvComp_off a x (Ne.symm hl)]
    fin_cases k3
    all_goals
      simp only [flrwCoordinateMetric_ginvComp, flrwMetricInvComp_space,
        flrwCoordinateMetric_gComp]
      fin_cases i <;> fin_cases j
    all_goals
      simp only [deriv_flrwMetricComp_time, deriv_flrwMetricComp_time_space,
        deriv_flrwMetricComp_space_time, deriv_flrwMetricComp_space a x _ _ _ hd]
      simp [flrwChristoffel]
      try field_simp [ha]
      try ring

/-- Explicit Weitzenböck torsion components of the diagonal flat FLRW tetrad:
`T^k_{ij} = H` for `k` spatial and `(i, j) = (t, k)`, `-H` for `(k, t)`, and zero otherwise. -/
lemma flrwTetradFrame_weitzenbockTorsion_eq (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0) (k i j : Fin 1 ⊕ Fin 3) :
    (flrwTetradFrame a x ha).weitzenbockTorsion (flrwTetradDeriv a x) k i j =
      if k ≠ Sum.inl 0 then
        (if i = Sum.inl 0 ∧ j = k then deriv a (flrwTime x) / a (flrwTime x)
         else if j = Sum.inl 0 ∧ i = k then -(deriv a (flrwTime x) / a (flrwTime x))
         else 0)
      else 0 := by
  rw [Tetrad.weitzenbockTorsion_eq]
  rcases k with k0 | k3
  · have hk0 : k0 = 0 := Subsingleton.elim k0 0
    subst hk0
    simp [flrwTetradFrame, flrwTetradInv_apply, flrwTetradDeriv,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
      Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
  · rw [Finset.sum_eq_single (Sum.inr k3)]
    · fin_cases k3
      all_goals
        fin_cases i <;> fin_cases j
      all_goals
        simp [flrwTetradFrame, flrwTetradInv_apply, flrwTetradDeriv,
          Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
        try field_simp [ha]
        try ring
    · intro A _ hA
      rcases A with A0 | A3
      · simp [flrwTetradFrame, flrwTetradInv_apply]
      · simp [flrwTetradFrame, flrwTetradInv_apply, hA]
    · intro h
      exact absurd (Finset.mem_univ (Sum.inr k3)) h

/-- Torsion trace of the flat FLRW Weitzenböck torsion is `3 H` in the time slot and zero
spatially. -/
private lemma flrw_torsionTrace_eq (a : ℝ → ℝ) (x : SpaceTime 3) (ha : a (flrwTime x) ≠ 0)
    (j : Fin 1 ⊕ Fin 3) :
    torsionTrace ((flrwTetradFrame a x ha).weitzenbockTorsion (flrwTetradDeriv a x)) j =
      if j = Sum.inl 0 then 3 * (deriv a (flrwTime x) / a (flrwTime x)) else 0 := by
  rw [torsionTrace, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [flrwTetradFrame_weitzenbockTorsion_eq]
  rcases j with j0 | j3
  · fin_cases j0
    simp [Fin.sum_univ_three]
    ring
  · fin_cases j3 <;> simp

/-- Superpotential components of the flat FLRW tetrad on the upstream coordinate metric. -/
private lemma flrw_superpotential_eq (a : ℝ → ℝ) (x : SpaceTime 3) (ha : a (flrwTime x) ≠ 0)
    (k i j : Fin 1 ⊕ Fin 3) :
    superpotential (flrwCoordinateMetric a) x
        ((flrwTetradFrame a x ha).weitzenbockTorsion (flrwTetradDeriv a x)) k i j =
      if k ≠ Sum.inl 0 ∧ i = Sum.inl 0 ∧ j = k then
        -(a (flrwTime x) ^ 2 * (deriv a (flrwTime x) / a (flrwTime x)))
      else if k ≠ Sum.inl 0 ∧ j = Sum.inl 0 ∧ i = k then
        a (flrwTime x) ^ 2 * (deriv a (flrwTime x) / a (flrwTime x))
      else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp [superpotential, flrwCoordinateMetric_gComp, flrwMetricComp,
      flrwTetradFrame_weitzenbockTorsion_eq, flrw_torsionTrace_eq,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    try field_simp [ha]
    try ring

/-- Exact agreement between the general teleparallel torsion scalar `torsionScalar` applied to the
flat FLRW comoving tetrad `flrwTetradFrame` and the closed-form scalar `flrwTorsionScalar`. -/
lemma torsionScalar_flrw_eq_flrwTorsionScalar (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0) :
    torsionScalar (flrwCoordinateMetric a) x
        ((flrwTetradFrame a x ha).weitzenbockTorsion (flrwTetradDeriv a x)) =
      flrwTorsionScalar a (flrwTime x) := by
  have hg : ∀ r p : Fin 1 ⊕ Fin 3, flrwMetricComp a x r p =
      if r = p then
        Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 3 => (a (flrwTime x)) ^ 2) r
      else 0 := by
    intro r p
    rfl
  have hginv : ∀ r p : Fin 1 ⊕ Fin 3, flrwMetricInvComp a x r p =
      if r = p then
        Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 3 => ((a (flrwTime x)) ^ 2)⁻¹) r
      else 0 := by
    intro r p
    rfl
  simp only [torsionScalar, flrwCoordinateMetric_gComp, flrwCoordinateMetric_ginvComp,
    hg, hginv, flrw_superpotential_eq, flrwTetradFrame_weitzenbockTorsion_eq,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp [flrwTorsionScalar, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  field_simp [ha]
  ring

/-- Near a point where `a(t) ≠ 0`, the closed-form Christoffel symbols equal the
coordinate-metric connection on a neighbourhood. -/
lemma eventually_flrwChristoffel_eq (a : ℝ → ℝ) {x : SpaceTime 3}
    (ha : a (flrwTime x) ≠ 0)
    (hd_nhds : ∀ᶠ s in nhds (flrwTime x), DifferentiableAt ℝ a s)
    (k i j : Fin 1 ⊕ Fin 3) :
    (fun y => (flrwCoordinateMetric a).christoffel y k i j) =ᶠ[nhds x]
      fun y => flrwChristoffel a y k i j := by
  have hcoord : Continuous (fun y : SpaceTime 3 => flrwTime y) :=
    (Lorentz.Vector.coordCLM (Sum.inl 0)).continuous
  have hreg : ∀ᶠ y in nhds x, a (flrwTime y) ≠ 0 :=
    ((mem_of_mem_nhds hd_nhds).continuousAt.comp hcoord.continuousAt).eventually_ne ha
  have hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ a (flrwTime y) :=
    hcoord.continuousAt.tendsto.eventually hd_nhds
  filter_upwards [hreg, hdiff] with y hy hdy
  exact flrwChristoffel_eq a hy hdy k i j

/-- Time derivative of the closed-form flat FLRW Christoffel profiles. -/
noncomputable def flrwChristoffelDeriv (a : ℝ → ℝ) (t : ℝ)
    (k i j : Fin 1 ⊕ Fin 3) : ℝ :=
  if k = Sum.inl 0 then
    (if i = j ∧ i ≠ Sum.inl 0 then
       deriv (deriv a) t * a t + (deriv a t) ^ 2
     else 0)
  else
    (if (i = Sum.inl 0 ∧ j = k) ∨ (i = k ∧ j = Sum.inl 0) then
       (deriv (deriv a) t * a t - (deriv a t) ^ 2) / (a t) ^ 2
     else 0)

private lemma deriv_flrw_profile_mul (a : ℝ → ℝ) (x : SpaceTime 3)
    (hda : DifferentiableAt ℝ a (flrwTime x))
    (hd2 : DifferentiableAt ℝ (deriv a) (flrwTime x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => a (flrwTime y) * deriv a (flrwTime y)) x =
      (deriv (deriv a) (flrwTime x) * a (flrwTime x) + (deriv a (flrwTime x)) ^ 2) *
        (if μ = Sum.inl 0 then 1 else 0) := by
  rw [deriv_flrw_profile (fun s : ℝ => a s * deriv a s) x (hda.mul hd2) μ]
  have hderiv : deriv (fun s : ℝ => a s * deriv a s) (flrwTime x) =
      deriv (deriv a) (flrwTime x) * a (flrwTime x) + (deriv a (flrwTime x)) ^ 2 := by
    have h := (hda.hasDerivAt.mul hd2.hasDerivAt).deriv
    convert h using 1 <;> ring
  rw [hderiv]

private lemma deriv_flrw_profile_hubble (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0)
    (hda : DifferentiableAt ℝ a (flrwTime x))
    (hd2 : DifferentiableAt ℝ (deriv a) (flrwTime x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => deriv a (flrwTime y) / a (flrwTime y)) x =
      ((deriv (deriv a) (flrwTime x) * a (flrwTime x) - (deriv a (flrwTime x)) ^ 2) /
          (a (flrwTime x)) ^ 2) *
        (if μ = Sum.inl 0 then 1 else 0) := by
  rw [deriv_flrw_profile (fun s : ℝ => deriv a s / a s) x (hd2.div hda ha) μ]
  have hderiv : deriv (fun s : ℝ => deriv a s / a s) (flrwTime x) =
      (deriv (deriv a) (flrwTime x) * a (flrwTime x) - (deriv a (flrwTime x)) ^ 2) /
        (a (flrwTime x)) ^ 2 := by
    have h := (hd2.hasDerivAt.div hda.hasDerivAt ha).deriv
    convert h using 1 <;> ring
  rw [hderiv]

/-- Coordinate derivative of the closed-form flat FLRW Christoffel profiles. -/
lemma deriv_flrwChristoffel_profile (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0)
    (hda : DifferentiableAt ℝ a (flrwTime x))
    (hd2 : DifferentiableAt ℝ (deriv a) (flrwTime x))
    (μ k i j : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => flrwChristoffel a y k i j) x =
      flrwChristoffelDeriv a (flrwTime x) k i j * (if μ = Sum.inl 0 then 1 else 0) := by
  by_cases hk : k = Sum.inl 0
  · subst hk
    by_cases hi : i = j ∧ i ≠ Sum.inl 0
    · have hfun : (fun y => flrwChristoffel a y (Sum.inl 0) i j) =
          fun y => a (flrwTime y) * deriv a (flrwTime y) := by
        funext y
        rw [flrwChristoffel, if_pos rfl, if_pos hi]
      rw [hfun, deriv_flrw_profile_mul a x hda hd2 μ]
      rw [flrwChristoffelDeriv, if_pos rfl, if_pos hi]
    · have hfun : (fun y => flrwChristoffel a y (Sum.inl 0) i j) = fun _ => 0 := by
        funext y
        rw [flrwChristoffel, if_pos rfl, if_neg hi]
      rw [hfun, SpaceTime.deriv_const_at, flrwChristoffelDeriv, if_pos rfl, if_neg hi]
      simp
  · by_cases h1 : i = Sum.inl 0 ∧ j = k
    · have hcond : (i = Sum.inl 0 ∧ j = k) ∨ (i = k ∧ j = Sum.inl 0) := Or.inl h1
      have hfun : (fun y => flrwChristoffel a y k i j) =
          fun y => deriv a (flrwTime y) / a (flrwTime y) := by
        funext y
        rw [flrwChristoffel, if_neg hk, if_pos hcond]
      rw [hfun, deriv_flrw_profile_hubble a x ha hda hd2 μ]
      rw [flrwChristoffelDeriv, if_neg hk, if_pos hcond]
    · by_cases h2 : i = k ∧ j = Sum.inl 0
      · have hcond : (i = Sum.inl 0 ∧ j = k) ∨ (i = k ∧ j = Sum.inl 0) := Or.inr h2
        have hfun : (fun y => flrwChristoffel a y k i j) =
            fun y => deriv a (flrwTime y) / a (flrwTime y) := by
          funext y
          rw [flrwChristoffel, if_neg hk, if_pos hcond]
        rw [hfun, deriv_flrw_profile_hubble a x ha hda hd2 μ]
        rw [flrwChristoffelDeriv, if_neg hk, if_pos hcond]
      · have hncond : ¬((i = Sum.inl 0 ∧ j = k) ∨ (i = k ∧ j = Sum.inl 0)) := by
          tauto
        have hfun : (fun y => flrwChristoffel a y k i j) = fun _ => 0 := by
          funext y
          rw [flrwChristoffel, if_neg hk, if_neg hncond]
        rw [hfun, SpaceTime.deriv_const_at, flrwChristoffelDeriv, if_neg hk, if_neg hncond]
        simp

/-- Coordinate derivative of the coordinate-metric flat FLRW Christoffel symbols. -/
private lemma deriv_coordinateChristoffel_eq (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0)
    (hd_nhds : ∀ᶠ s in nhds (flrwTime x), DifferentiableAt ℝ a s)
    (hd2 : DifferentiableAt ℝ (deriv a) (flrwTime x))
    (μ k i j : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => (flrwCoordinateMetric a).christoffel y k i j) x =
      flrwChristoffelDeriv a (flrwTime x) k i j * (if μ = Sum.inl 0 then 1 else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventually_flrwChristoffel_eq a ha hd_nhds k i j)]
  exact deriv_flrwChristoffel_profile a x ha (mem_of_mem_nhds hd_nhds) hd2 μ k i j

/-- Diagonal flat FLRW Ricci components in Cartesian comoving coordinates. -/
private lemma ricciComp_flrw_diag (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0)
    (hd_nhds : ∀ᶠ s in nhds (flrwTime x), DifferentiableAt ℝ a s)
    (hd2 : DifferentiableAt ℝ (deriv a) (flrwTime x)) (σ : Fin 1 ⊕ Fin 3) :
    (flrwCoordinateMetric a).ricciComp x σ σ =
      if σ = Sum.inl 0 then
        -3 * deriv (deriv a) (flrwTime x) / a (flrwTime x)
      else
        deriv (deriv a) (flrwTime x) * a (flrwTime x) + 2 * (deriv a (flrwTime x)) ^ 2 := by
  have hda : DifferentiableAt ℝ a (flrwTime x) := mem_of_mem_nhds hd_nhds
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [deriv_coordinateChristoffel_eq a x ha hd_nhds hd2,
    flrwChristoffel_eq a ha hda]
  fin_cases σ
  all_goals
    simp [flrwChristoffel, flrwChristoffelDeriv]
    field_simp [ha]
    ring

/-- Closed-form flat FLRW scalar curvature `R = 6 (a'' / a + (a' / a)²)`. -/
lemma ricciScalar_flrw_eq (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0)
    (hd_nhds : ∀ᶠ s in nhds (flrwTime x), DifferentiableAt ℝ a s)
    (hd2 : DifferentiableAt ℝ (deriv a) (flrwTime x)) :
    (flrwCoordinateMetric a).ricciScalar x =
      6 * (deriv (deriv a) (flrwTime x) / a (flrwTime x) +
        (deriv a (flrwTime x) / a (flrwTime x)) ^ 2) := by
  rw [CoordinateMetric.ricciScalar_eq_diag _ x (fun k l hkl => by
    rw [flrwCoordinateMetric_ginvComp]
    exact flrwMetricInvComp_off a x hkl)]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    flrwCoordinateMetric_ginvComp, flrwMetricInvComp_time, flrwMetricInvComp_space]
  rw [ricciComp_flrw_diag a x ha hd_nhds hd2 (Sum.inl 0)]
  simp only [ite_true]
  rw [ricciComp_flrw_diag a x ha hd_nhds hd2 (Sum.inr 0),
    ricciComp_flrw_diag a x ha hd_nhds hd2 (Sum.inr 1),
    ricciComp_flrw_diag a x ha hd_nhds hd2 (Sum.inr 2)]
  simp only [reduceCtorEq, ite_false]
  field_simp [ha]
  ring

/-- Exact teleparallel-to-Levi-Civita scalar curvature equivalence on flat FLRW (`k = 0`):
`R_LC = -T + B`. -/
lemma ricciScalar_flrw_flat_eq_neg_torsion_add_boundary (a : ℝ → ℝ) (x : SpaceTime 3)
    (ha : a (flrwTime x) ≠ 0)
    (hd_nhds : ∀ᶠ s in nhds (flrwTime x), DifferentiableAt ℝ a s)
    (hd2 : DifferentiableAt ℝ (deriv a) (flrwTime x)) :
    (flrwCoordinateMetric a).ricciScalar x =
      -flrwTorsionScalar a (flrwTime x) + flrwBoundaryTerm a (flrwTime x) := by
  rw [ricciScalar_flrw_eq a x ha hd_nhds hd2]
  simp only [flrwTorsionScalar, flrwBoundaryTerm]
  ring

/-- The scale factor `τ ↦ a(τ / c)` of a cosmological model as a function of coordinate time
`τ = c t`. -/
noncomputable def flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW) : ℝ → ℝ :=
  fun τ => U.a ⟨τ / (c : ℝ)⟩

/-- Evaluating `flrwScaleFactorOfReal` at `τ = c t` recovers the scale factor at cosmic time `t`. -/
lemma flrwScaleFactorOfReal_mul (c : SpeedOfLight) (U : Cosmology.FLRW) (t : Time) :
    flrwScaleFactorOfReal c U ((c : ℝ) * t.val) = U.a t := by
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  simp only [flrwScaleFactorOfReal, heq]

/-- Neighbourhood membership of the rescaled cosmic time `τ / c` in the model's open time
interval. -/
private lemma eventually_div_mem_I (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    ∀ᶠ τ in nhds ((c : ℝ) * t.val), (⟨τ / (c : ℝ)⟩ : Time) ∈ U.I := by
  have hcont : Continuous (fun τ : ℝ => (⟨τ / (c : ℝ)⟩ : Time)) :=
    Time.toRealCLE.symm.continuous.comp (continuous_id.div_const (c : ℝ))
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  exact (hcont.tendsto ((c : ℝ) * t.val)).eventually (heq.symm ▸ U.isOpen_I.mem_nhds ht)

/-- Pointwise derivative of the rescaled scale factor `τ ↦ a(τ / c)` in coordinate time `τ`. -/
lemma hasDerivAt_flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW) {τ : ℝ}
    (hτ : (⟨τ / (c : ℝ)⟩ : Time) ∈ U.I) :
    HasDerivAt (flrwScaleFactorOfReal c U) (Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ)) τ := by
  have h1 : HasDerivAt (fun s : ℝ => U.a ⟨s⟩) (Time.deriv U.a ⟨τ / (c : ℝ)⟩) (τ / (c : ℝ)) :=
    Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a hτ)
  have h2 : HasDerivAt (fun s : ℝ => s / (c : ℝ)) (1 / (c : ℝ)) τ :=
    (hasDerivAt_id τ).div_const (c : ℝ)
  have hcomp := h1.scomp τ h2
  convert hcomp using 1
  · rfl
  · simp [smul_eq_mul]
    ring

/-- First derivative of the rescaled scale factor at `τ = c t`: `da/dτ = (1 / c) ∂ₜ a`. -/
lemma deriv_flrwScaleFactorOfReal_eq (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    deriv (flrwScaleFactorOfReal c U) ((c : ℝ) * t.val) = Time.deriv U.a t / (c : ℝ) := by
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  have hτ : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) ∈ U.I := heq.symm ▸ ht
  simpa [heq] using (hasDerivAt_flrwScaleFactorOfReal c U hτ).deriv

/-- For a Physlib `Cosmology.FLRW` universe, `flrwTorsionScalar` reproduces `6 H²` in terms of
`Cosmology.FLRW.FriedmannEquation.hubbleConstant` (in units `c = 1`). -/
lemma flrwTorsionScalar_ofCosmology (U : Cosmology.FLRW) {t : Time} (ht : t ∈ U.I) :
    flrwTorsionScalar (flrwScaleFactorOfReal 1 U) t.val =
      6 * (Cosmology.FLRW.FriedmannEquation.hubbleConstant U.a t) ^ 2 := by
  have hd := deriv_flrwScaleFactorOfReal_eq 1 U ht
  have ha := flrwScaleFactorOfReal_mul 1 U t
  simp only [SpeedOfLight.val_one, one_mul, div_one] at hd ha
  simp only [flrwTorsionScalar, hd, ha, Cosmology.FLRW.FriedmannEquation.hubbleConstant]

end Teleparallel

end Modified

end GeneralRelativity
