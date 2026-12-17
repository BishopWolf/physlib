/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.InitialData.MaximalDevelopment

/-!

# Interface certificates for the reduced Cauchy problem and its completions

## i. Overview

This file records the reduced Cauchy, gauge-recovery and explicit-development interfaces together
with the unresolved propositions that a full formalisation of the Cauchy problem would have to
supply. The certificates are specifications, not existence theorems: no certificate is constructed
here, and none of the fields is asserted as true. `DevelopmentInterface`,
`MaximalDevelopmentCertificate` and the chart-level development predicate live in the imported
maximal-development module; this module adds the complementary interfaces without redefining them.

## ii. Key results

- `ReducedCauchyProblem`, `ReducedLocalExistenceCertificate` : the reduced Cauchy interface and its
  local existence/uniqueness input.
- `GaugeRecoveryProblem`, `GaugeRecoveryCertificate` : the gauge and constraint-propagation
  interface.
- `ExplicitDevelopmentObligations`, `ExplicitDevelopmentCertificate` : the explicit-solution
  recovery interface.
- `minkowskiChart_explicit_development` : the Minkowski chart is an explicit chart development.

## iii. Table of contents

- A. Reduced quasilinear hyperbolic system
- B. Gauge recovery and constraint propagation
- C. Explicit-solution cross-checks

## iv. References

* J. Sbierski, *On the existence of a maximal Cauchy development for the
  Einstein equations — a dezornification*, arXiv:1309.7591, §2, p. 2.
  [ref: sbierski_2013, p. 2]
-/

@[expose] public section

namespace GeneralRelativity.InitialData

universe u v

/-! ## A. Reduced quasilinear hyperbolic system -/

/-- The data of a reduced Cauchy problem. `Solution` is the type of reduced
solutions and the predicates are the interface; this structure does not
construct a solution or a reduced equation. -/
structure ReducedCauchyProblem (X : ChartSpacetime) where
  /-- The chart initial data: the spatial metric, extrinsic curvature and matter
  fields prescribed on the initial slice. -/
  data : ChartInitialData X
  /-- The type of reduced solutions: the objects claimed to be solutions of the
  reduced system. -/
  Solution : Type
  /-- The reduced equation holds: the object satisfies the second-order system
  obtained from the Einstein equations in the chosen reduction. -/
  IsSolution : Solution → Prop
  /-- The object takes the prescribed Cauchy data on the initial slice. -/
  HasCauchyData : Solution → Prop
  /-- The object satisfies the harmonic (wave) gauge condition, which is the
  gauge choice that makes the reduced system hyperbolic. -/
  IsWaveGauge : Solution → Prop

/-- The missing local-existence and uniqueness input for a reduced problem.
This is a certificate of an analytic theorem, not a proof of one. -/
structure ReducedLocalExistenceCertificate {X : ChartSpacetime}
    (P : ReducedCauchyProblem X) : Prop where
  /-- A local reduced solution with the prescribed data and gauge. -/
  local_existence : ∃ u : P.Solution,
    P.IsSolution u ∧ P.HasCauchyData u ∧ P.IsWaveGauge u
  /-- Local uniqueness of reduced solutions with the same data. -/
  local_uniqueness : ∀ u v : P.Solution,
    P.IsSolution u → P.IsSolution v →
    P.HasCauchyData u → P.HasCauchyData v → u = v

/-- A local-existence certificate supplies a reduced solution. -/
lemma ReducedLocalExistenceCertificate.exists_solution
    {X : ChartSpacetime} {P : ReducedCauchyProblem X}
    (h : ReducedLocalExistenceCertificate P) :
    ∃ u : P.Solution, P.IsSolution u ∧ P.HasCauchyData u ∧ P.IsWaveGauge u :=
  h.local_existence

/-- A local-existence certificate supplies local uniqueness. -/
lemma ReducedLocalExistenceCertificate.unique_solution
    {X : ChartSpacetime} {P : ReducedCauchyProblem X}
    (h : ReducedLocalExistenceCertificate P) {u v : P.Solution}
    (hu : P.IsSolution u) (hv : P.IsSolution v)
    (hu₀ : P.HasCauchyData u) (hv₀ : P.HasCauchyData v) : u = v :=
  h.local_uniqueness u v hu hv hu₀ hv₀

/-! ## B. Gauge recovery and constraint propagation -/

/-- The full-Einstein and constraint predicates attached to reduced solutions.
The fields are specifications; no implication between them is asserted. -/
structure GaugeRecoveryProblem {X : ChartSpacetime}
    (P : ReducedCauchyProblem X) where
  /-- The reduced solution satisfies the full Einstein equations. -/
  IsFullEinsteinSolution : P.Solution → Prop
  /-- The reduced solution preserves the ADM constraints. -/
  ConstraintsPreserved : P.Solution → Prop
  /-- The reduced solution satisfies the recovered gauge. -/
  GaugeRecovered : P.Solution → Prop

/-- The missing gauge-recovery and constraint-propagation input. -/
structure GaugeRecoveryCertificate {X : ChartSpacetime}
    {P : ReducedCauchyProblem X} (G : GaugeRecoveryProblem P) : Prop where
  /-- Every reduced solution satisfies the recovered gauge. -/
  gauge_recovered : ∀ u : P.Solution, P.IsSolution u → G.GaugeRecovered u
  /-- Every reduced solution satisfies the full Einstein equations. -/
  full_einstein : ∀ u : P.Solution, P.IsSolution u → G.IsFullEinsteinSolution u
  /-- Every reduced solution preserves the constraints. -/
  constraints_preserved : ∀ u : P.Solution, P.IsSolution u → G.ConstraintsPreserved u

/-- A gauge-recovery certificate gives gauge recovery. -/
lemma GaugeRecoveryCertificate.gaugeRecovered
    {X : ChartSpacetime} {P : ReducedCauchyProblem X}
    {G : GaugeRecoveryProblem P} (h : GaugeRecoveryCertificate G)
    {u : P.Solution} (hu : P.IsSolution u) : G.GaugeRecovered u :=
  h.gauge_recovered u hu

/-- A gauge-recovery certificate gives the full Einstein equations. -/
lemma GaugeRecoveryCertificate.satisfiesEinstein
    {X : ChartSpacetime} {P : ReducedCauchyProblem X}
    {G : GaugeRecoveryProblem P} (h : GaugeRecoveryCertificate G)
    {u : P.Solution} (hu : P.IsSolution u) : G.IsFullEinsteinSolution u :=
  h.full_einstein u hu

/-- A gauge-recovery certificate gives constraint preservation. -/
lemma GaugeRecoveryCertificate.preservesConstraints
    {X : ChartSpacetime} {P : ReducedCauchyProblem X}
    {G : GaugeRecoveryProblem P} (h : GaugeRecoveryCertificate G)
    {u : P.Solution} (hu : P.IsSolution u) : G.ConstraintsPreserved u :=
  h.constraints_preserved u hu

/-! ## C. Explicit-solution cross-checks -/

/-- Minkowski is a chart-level explicit development of its flat initial data. -/
lemma minkowskiChart_explicit_development :
    ∃ D : ChartInitialData minkowskiChart,
      minkowskiChart.IsChartDevelopment D :=
  ⟨minkowskiChartInitialData, minkowskiChart_isChartDevelopment⟩

/-- The four explicit-solution recovery obligations. Each field is a
proposition to be instantiated with an actual development theorem; none is
asserted here. -/
structure ExplicitDevelopmentObligations where
  /-- Schwarzschild is recovered as a development of its initial data. -/
  schwarzschild : Prop
  /-- Schwarzschild–de Sitter is recovered as a development of its initial data. -/
  deSitter : Prop
  /-- Kerr is recovered as a development of its initial data. -/
  kerr : Prop
  /-- FLRW is recovered as a development of its initial data. -/
  flrw : Prop

/-- The missing explicit-solution recovery input. -/
structure ExplicitDevelopmentCertificate (O : ExplicitDevelopmentObligations) : Prop where
  /-- The Schwarzschild recovery obligation. -/
  schwarzschild : O.schwarzschild
  /-- The Schwarzschild–de Sitter recovery obligation. -/
  deSitter : O.deSitter
  /-- The Kerr recovery obligation. -/
  kerr : O.kerr
  /-- The FLRW recovery obligation. -/
  flrw : O.flrw

/-- An explicit-development certificate gives the Schwarzschild cross-check. -/
lemma ExplicitDevelopmentCertificate.schwarzschild_recovered
    {O : ExplicitDevelopmentObligations} (h : ExplicitDevelopmentCertificate O) :
    O.schwarzschild :=
  h.schwarzschild

/-- An explicit-development certificate gives the de Sitter cross-check. -/
lemma ExplicitDevelopmentCertificate.deSitter_recovered
    {O : ExplicitDevelopmentObligations} (h : ExplicitDevelopmentCertificate O) :
    O.deSitter :=
  h.deSitter

/-- An explicit-development certificate gives the Kerr cross-check. -/
lemma ExplicitDevelopmentCertificate.kerr_recovered
    {O : ExplicitDevelopmentObligations} (h : ExplicitDevelopmentCertificate O) :
    O.kerr :=
  h.kerr

/-- An explicit-development certificate gives the FLRW cross-check. -/
lemma ExplicitDevelopmentCertificate.flrw_recovered
    {O : ExplicitDevelopmentObligations} (h : ExplicitDevelopmentCertificate O) :
    O.flrw :=
  h.flrw

end GeneralRelativity.InitialData
