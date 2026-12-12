module

public import PhyslibAlpha.Relativity.General.Metrics.Parabolic.RiemannCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace GeneralRelativity

namespace Metrics.Parabolic

namespace ParabolicMetric

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

example (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather_any S x hx]
    | rw [deriv_christoffel_thetathetatheta_any S x hx]
    | rw [deriv_christoffel_thetaphiphi_any S x hx]
    | rw [deriv_christoffel_rthetatheta_any S x hf]
    | rw [deriv_christoffel_rphiphi_any S x hf]
    | rw [deriv_christoffel_phiphir_any S x hx]
    | rw [deriv_christoffel_phiphitheta_any S x hx]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_thetather_symm S x]
    | rw [deriv_christoffel_phiphir_symm S x]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf
  trace_state

end ParabolicMetric

end Metrics.Parabolic

end GeneralRelativity
