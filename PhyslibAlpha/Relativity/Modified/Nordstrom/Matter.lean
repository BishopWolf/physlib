/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Nordstrom.Basic

/-!

# Matter coupling in Nordström scalar gravity

Perfect-fluid matter sources in Nordström's theory, where the conformally flat field equation
couples to the stress-energy trace `T = ρ - 3 p`, including dust and trace-free radiation.

## i. Overview

In the Einstein–Fokker formulation of Nordström's theory the gravitational field equation is
`R = 24 π T`, where `T` is the trace of the matter stress-energy tensor. For a perfect fluid with
energy density `ρ` and pressure `p` in the `+---` convention this trace is `ρ - 3 p`. Thus dust
(`p = 0`) couples with trace `ρ`, while radiation (`p = ρ/3`) has vanishing trace and does not
source the scalar field. The field equation is equivalent to the scalar wave equation
`□φ = -4 π φ³ T` by the Einstein–Fokker identity.

## ii. Key results

- `perfectFluidTrace` : the perfect-fluid stress-energy trace `ρ - 3 p`.
- `NordstromPerfectFluid`, `NordstromPerfectFluid.fieldEquation_iff` : perfect-fluid matter data
  and the equivalence of the geometric and scalar field equations.
- `dustFluid`, `dustFluid_fieldEquation_iff` : pressureless dust sourced by `ρ`.
- `radiationFluid`, `radiationFluid_fieldEquation_iff` : trace-free radiation, for which the
  scalar field satisfies the source-free wave equation `□φ = 0`.

## iii. Table of contents

- A. Perfect-fluid matter and the trace source
- B. Dust and trace-free radiation

## iv. References

* G. Nordström, *Zur Theorie der Gravitation vom Standpunkt des Relativitätsprinzips*, Annalen der
  Physik 347, pp. 533-554 (1913). [ref: Nordstrom1913]
* A. Einstein and A. D. Fokker, *Die Nordströmsche Gravitationstheorie vom Standpunkt des absoluten
  Differentialkalküls*, Annalen der Physik 349, pp. 321-328 (1914). [ref: EinsteinFokker1914]

-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Nordstrom

open CoordinateMetric SpaceTime

/-!
## A. Perfect-fluid matter and the trace source

A perfect fluid in the `+---` convention has stress-energy trace `ρ - 3 p`; the scalar field
equation couples to this trace rather than to the energy density alone.
-/

/-- The trace `T = ρ - 3 p` of a perfect-fluid stress-energy tensor in the `+---` convention. -/
noncomputable def perfectFluidTrace (rho p : ℝ) : ℝ :=
  rho - 3 * p

/-- Perfect-fluid matter content of a Nordström spacetime: energy density `ρ` and pressure `p`
as fields on spacetime. -/
structure NordstromPerfectFluid where
  /-- Energy density `ρ` of the fluid. -/
  rho : SpaceTime 3 → ℝ
  /-- Pressure `p` of the fluid. -/
  p : SpaceTime 3 → ℝ

/-- The stress-energy trace `T = ρ - 3 p` of a `NordstromPerfectFluid`. -/
noncomputable def NordstromPerfectFluid.trace (F : NordstromPerfectFluid) (x : SpaceTime 3) : ℝ :=
  perfectFluidTrace (F.rho x) (F.p x)

/-- The geometric Einstein–Fokker field equation sourced by the perfect-fluid trace:
`R = 24 π T`. -/
def NordstromPerfectFluid.FieldEquation (N : NordstromSpacetime) (F : NordstromPerfectFluid)
    (x : SpaceTime 3) : Prop :=
  N.metric.ricciScalar x = 24 * Real.pi * F.trace x

/-- The scalar wave equation sourced by the perfect-fluid trace:
`□φ = -4 π φ³ T`. -/
def NordstromPerfectFluid.ScalarEquation (N : NordstromSpacetime) (F : NordstromPerfectFluid)
    (x : SpaceTime 3) : Prop :=
  minkowskiDalembertian N.φ x = -4 * Real.pi * N.φ x ^ 3 * F.trace x

/-- The Einstein–Fokker identity identifies the geometric perfect-fluid field equation with the
scalar wave equation sourced by the trace `T = ρ - 3 p`. -/
lemma NordstromPerfectFluid.fieldEquation_iff (N : NordstromSpacetime) (F : NordstromPerfectFluid)
    (x : SpaceTime 3) (hφ : N.φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 N.φ x) :
    F.FieldEquation N x ↔ F.ScalarEquation N x := by
  unfold NordstromPerfectFluid.FieldEquation NordstromPerfectFluid.ScalarEquation
  exact N.einsteinFokker_iff x hφ hc2 (F.trace x)

/-!
## B. Dust and trace-free radiation

The two standard perfect-fluid cases illustrate the trace coupling: dust has trace `ρ`, while
radiation has `p = ρ/3` and hence vanishing trace.
-/

/-- Pressureless dust: `p = 0` everywhere. -/
noncomputable def dustFluid (rho : SpaceTime 3 → ℝ) : NordstromPerfectFluid where
  rho := rho
  p := fun _ => 0

/-- The trace of dust is its energy density `ρ`. -/
lemma dustFluid_trace (rho : SpaceTime 3 → ℝ) (x : SpaceTime 3) :
    (dustFluid rho).trace x = rho x := by
  simp [dustFluid, NordstromPerfectFluid.trace, perfectFluidTrace]

/-- The field equation for dust is `R = 24 π ρ`, equivalently `□φ = -4 π φ³ ρ`. -/
lemma dustFluid_fieldEquation_iff (N : NordstromSpacetime) (rho : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (hφ : N.φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 N.φ x) :
    (dustFluid rho).FieldEquation N x ↔
      minkowskiDalembertian N.φ x = -4 * Real.pi * N.φ x ^ 3 * rho x := by
  simpa [NordstromPerfectFluid.FieldEquation, NordstromPerfectFluid.ScalarEquation,
    dustFluid, NordstromPerfectFluid.trace, perfectFluidTrace] using
    (dustFluid rho).fieldEquation_iff N x hφ hc2

/-- Radiation: equation of state `p = ρ / 3`. -/
noncomputable def radiationFluid (rho : SpaceTime 3 → ℝ) : NordstromPerfectFluid where
  rho := rho
  p := fun x => rho x / 3

/-- Radiation has vanishing stress-energy trace. -/
lemma radiationFluid_trace (rho : SpaceTime 3 → ℝ) (x : SpaceTime 3) :
    (radiationFluid rho).trace x = 0 := by
  simp only [radiationFluid, NordstromPerfectFluid.trace, perfectFluidTrace]
  ring

/-- Trace-free radiation does not source the Nordström scalar field: for radiation the field
 equation is equivalent to the source-free wave equation `□φ = 0`. -/
lemma radiationFluid_fieldEquation_iff (N : NordstromSpacetime) (rho : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (hφ : N.φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 N.φ x) :
    (radiationFluid rho).FieldEquation N x ↔ minkowskiDalembertian N.φ x = 0 := by
  have h := (radiationFluid rho).fieldEquation_iff N x hφ hc2
  unfold NordstromPerfectFluid.FieldEquation at h ⊢
  unfold NordstromPerfectFluid.ScalarEquation at h
  rw [radiationFluid_trace rho x] at h ⊢
  simpa using h

end Nordstrom

end Modified

end GeneralRelativity
