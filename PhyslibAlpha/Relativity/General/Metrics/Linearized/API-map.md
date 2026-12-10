# Linearized metric perturbations

## Abstract (Alpha)

A metric perturbation is a small symmetric correction to the flat metric of Minkowski spacetime.
Keeping only its first order one builds the Christoffel symbols, the Riemann, Ricci and Einstein
tensors of the perturbed metric, the gauge transformations that leave the geometry unchanged, and
the flat-space operators that the field equations become in a suitable gauge, together with the two
perturbations every physicist meets first, the weak-field Newtonian one and the plane
transverse-traceless gravitational wave.

## Content (Alpha)

A metric perturbation is a symmetric rank-two covariant field on the chart of Minkowski spacetime,
small enough that the theory keeps only its first order, and with twice differentiable components
so that the curvature of the perturbed metric exists. {1} Two perturbations are equal once their
fields agree at every chart point, so components may be manipulated without unfolding the
structure, and the pointwise sum of two perturbations has the sum of their components. [1]

The first-order Christoffel symbols of the perturbed metric are the symmetric gradient of the
perturbation, and they are symmetric in their two lower indices. [2] Differentiating them gives the
first-order Riemann tensor, antisymmetric in its first two and in its last two indices like the
exact Riemann tensor. [3] Contracting the first and third indices of the Riemann tensor gives the
linearized Ricci tensor, and contracting that with the flat inverse metric gives the linearized
Ricci scalar. [4] The linearized Einstein tensor is the trace-reversed combination of the Ricci
tensor and the Ricci scalar, and contracting it with the flat inverse metric gives minus the Ricci
scalar in four dimensions. [5]

Trace reversal replaces the perturbation by the combination that diagonalizes the principal part of
the field equations, using the trace of the perturbation, the contraction of its components with
the flat inverse metric. [6] The only contraction needed to compute it is the cross contraction of
the flat metric with its inverse, which is the dimension plus one; trace reversal negates the trace
and is an involution, so it can be undone. [6]

An infinitesimal coordinate transformation shifts a perturbation by a pure-gauge term, the
symmetric gradient of the displacement, and perturbations that differ by such a term describe the
same geometry. [7] The gauge transformation is the sum of the perturbation with that pure-gauge
term, and its components are the components of the perturbation plus the symmetric gradient. [7]
The divergence of the trace-reversed perturbation is a vector, and the Lorenz gauge condition is
its vanishing, which is the condition under which the field equations become a wave equation for
the trace-reversed perturbation rather than a coupled system. [8] {3}

Away from matter the first-order Einstein tensor must vanish, and that is the linearized vacuum field
equation. [15] Because every step from the perturbation to the Einstein tensor is linear in the
components of the perturbation, two perturbations that each solve the vacuum equations have a sum
that solves them, and a multiple of a solution is again a solution: weak-field solutions superpose.
[14] [15]

The weak-field limit of a slowly moving source is the isotropic perturbation built from a scalar
potential: its diagonal components are twice the potential with a minus sign and its off-diagonal
components vanish. [9] Gravitational radiation in the transverse-traceless gauge is a plane wave
travelling along one axis, with two polarization amplitudes and a profile in the phase of the wave.
Only the two polarizations in the transverse plane are excited, no component along the direction of
propagation is turned on, and the two diagonal transverse components add to zero. [10] {2}

The flat-space operators are stated on scalar fields of spacetime rather than on lists of
coordinates. A constant-time slice places a point of space at a fixed time, and differentiating a
field on spacetime along the slice is the matching chart derivative. [11] The spatial Laplacian is
the sum of the second spatial chart derivatives, and it agrees with the Laplacian on space of the
restriction of the field to the slice through the chosen point. [12] The flat wave operator is
minus the second time derivative plus the spatial Laplacian, and on a static field it reduces to the
spatial Laplacian. [13]

## Lean References

1. PhyslibAlpha/Relativity/General/Metrics/Linearized/Basic.lean — `MetricPerturbation`,
   `MetricPerturbation.hComp`, `MetricPerturbation.hComp_symm`, `MetricPerturbation.IsC2At`,
   `MetricPerturbation.add`, `MetricPerturbation.ext`
2. PhyslibAlpha/Relativity/General/Metrics/Linearized/Christoffel.lean — `linearizedChristoffel`,
   `linearizedChristoffel_symm`, `differentiableAt_linearizedChristoffel`
3. PhyslibAlpha/Relativity/General/Metrics/Linearized/RiemannCurv.lean — `linearizedRiemann`,
   `linearizedRiemann_antisymm`
4. PhyslibAlpha/Relativity/General/Metrics/Linearized/RicciCurv.lean — `linearizedRicci`,
   `linearizedRicciScalar`, `linearizedRicciScalar_def`
5. PhyslibAlpha/Relativity/General/Metrics/Linearized/EinsteinCurv.lean — `linearizedEinstein`,
   `linearizedEinstein_def`, `sum_ginvComp_mul_linearizedEinstein`
6. PhyslibAlpha/Relativity/General/Metrics/Linearized/TraceReversed.lean — `perturbationTrace`,
   `perturbationTrace_def`, `MetricPerturbation.traceReversed`,
   `MetricPerturbation.hComp_traceReversed`, `MetricPerturbation.traceReversed_trace`,
   `MetricPerturbation.traceReversed_involutive`
7. PhyslibAlpha/Relativity/General/Metrics/Linearized/GaugeTransform.lean —
   `MetricPerturbation.pureGauge`, `MetricPerturbation.pureGauge_hComp`,
   `MetricPerturbation.gaugeTransform`, `MetricPerturbation.gaugeTransform_hComp`
8. PhyslibAlpha/Relativity/General/Metrics/Linearized/LorenzGauge.lean — `lorenzDivergence`,
   `IsLorenzGauge`
9. PhyslibAlpha/Relativity/General/Metrics/Linearized/NewtonianPerturbation.lean —
   `newtonianPerturbation`, `newtonianPerturbation_hComp_self`,
   `newtonianPerturbation_hComp_of_ne`
10. PhyslibAlpha/Relativity/General/Metrics/Linearized/PlaneWave.lean — `PlaneWave`,
    `PlaneWave.phase`, `PlaneWave.perturbation`, `PlaneWave.perturbation_hComp_xx`,
    `PlaneWave.perturbation_hComp_of_propagation`, `PlaneWave.perturbation_hComp_add_trace`
11. PhyslibAlpha/SpaceAndTime/SpaceTime/SpatialSlice.lean — `spatialSliceEmbedding`,
    `spatialSliceLinearMap`, `spaceDeriv_comp_spatialSliceEmbedding`
12. PhyslibAlpha/SpaceAndTime/SpaceTime/SpatialLaplacian.lean — `spatialLaplacian`,
    `spatialLaplacian_eq_space_laplacian`
13. PhyslibAlpha/SpaceAndTime/SpaceTime/MinkowskiDalembertian.lean — `minkowskiDalembertian`,
    `minkowskiDalembertian_eq_spatialLaplacian_of_static`
14. PhyslibAlpha/Relativity/General/Metrics/Linearized/Linearity.lean —
    `linearizedChristoffel_add`, `linearizedRiemann_add`, `linearizedRicci_add`,
    `linearizedRicciScalar_add`, `linearizedEinstein_add`, `linearizedChristoffel_scale`,
    `linearizedEinstein_scale`
15. PhyslibAlpha/Relativity/General/Metrics/Linearized/EinsteinVacuum.lean —
    `linearizedEinsteinVacuum`, `linearizedEinsteinVacuum.add`, `linearizedEinsteinVacuum.scale`

## References

1. R. M. Wald, General Relativity, University of Chicago Press (1984), Ch. 4.
2. C. W. Misner, K. S. Thorne and J. A. Wheeler, Gravitation, W. H. Freeman (1973), Ch. 35.
3. S. M. Carroll, Lecture Notes on General Relativity (1997), arXiv:gr-qc/9712019, Ch. 6.
