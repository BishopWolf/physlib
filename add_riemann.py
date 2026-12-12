BLOCK = '''/-- %(doc)s -/
lemma %(name)s (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (%(i1)s) (%(i2)s) (%(i3)s) (%(i4)s) =
%(value)s := by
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

'''

V1 = '''      -S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) * radialCoord x *
            (S.metricFn (radialCoord x))⁻¹ * (1 / 2) +
          S.metricFn (radialCoord x) * radialCoord x ^ 2 * (S.scale x)⁻¹ -
        deriv S.metricFn (radialCoord x) * radialCoord x'''

V2 = '''      -(polarAngle x ^ 2 * (S.scale x)⁻¹ ^ 2) +
        radialCoord x * (S.scale x)⁻¹ * deriv S.metricFn (radialCoord x) *
          (S.metricFn (radialCoord x))⁻¹ * (-1 / 2)'''

V3 = '''      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) * radialCoord x *
            polarAngle x ^ 2 * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) +
          S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 * (radialCoord x)⁻¹ -
        S.metricFn (radialCoord x) * polarAngle x ^ 2 -
      deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2'''

V4 = '''      (radialCoord x)⁻¹ * deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
        (-1 / 2)'''

V5 = '''      radialCoord x ^ 2 * polarAngle x * (S.scale x)⁻¹ * (polarAngle x)⁻¹ -
          radialCoord x ^ 2 * polarAngle x ^ 2 * (S.scale x)⁻¹ * S.metricFn (radialCoord x) -
        radialCoord x ^ 4 * (S.scale x)⁻¹ ^ 2'''

V6 = '''      polarAngle x * (polarAngle x)⁻¹ * (S.scale x)⁻¹ -
        radialCoord x * (radialCoord x)⁻¹ * S.metricFn (radialCoord x)'''

V7 = '''      -(S.metricFn (radialCoord x) * radialCoord x * polarAngle x * 2) +
          S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 * (polarAngle x)⁻¹ +
        S.metricFn (radialCoord x) * radialCoord x ^ 3 * polarAngle x * (S.scale x)⁻¹'''

V8 = '''      -(radialCoord x * polarAngle x ^ 3 * (S.scale x)⁻¹ ^ 2 * 2) +
          radialCoord x ^ 2 * polarAngle x * (S.scale x)⁻¹ * (radialCoord x)⁻¹ -
        radialCoord x ^ 3 * polarAngle x * (S.scale x)⁻¹ ^ 2'''

CASES = [
    dict(name='riemann_thetarthetar', value=V1,
         doc='`R^σ_{τστ}` for the static parabolic metric.',
         i1='Sum.inr 0', i2='Sum.inr 1', i3='Sum.inr 0', i4='Sum.inr 1'),
    dict(name='riemann_rthetartheta', value=V2,
         doc='`R^τ_{στσ}` for the static parabolic metric.',
         i1='Sum.inr 1', i2='Sum.inr 0', i3='Sum.inr 1', i4='Sum.inr 0'),
    dict(name='riemann_phirphir', value=V3,
         doc='`R^σ_{φσφ}` for the static parabolic metric.',
         i1='Sum.inr 0', i2='Sum.inr 2', i3='Sum.inr 0', i4='Sum.inr 2'),
    dict(name='riemann_rphirphi', value=V4,
         doc='`R^φ_{σφσ}` for the static parabolic metric.',
         i1='Sum.inr 2', i2='Sum.inr 0', i3='Sum.inr 2', i4='Sum.inr 0'),
    dict(name='riemann_phithetaphitheta', value=V5,
         doc='`R^τ_{φτφ}` for the static parabolic metric.',
         i1='Sum.inr 1', i2='Sum.inr 2', i3='Sum.inr 1', i4='Sum.inr 2'),
    dict(name='riemann_thetaphithetaphi', value=V6,
         doc='`R^φ_{τφτ}` for the static parabolic metric.',
         i1='Sum.inr 2', i2='Sum.inr 1', i3='Sum.inr 2', i4='Sum.inr 1'),
    dict(name='riemann_rphithetaphi', value=V7,
         doc='`R^σ_{φτφ}`, the component that mixes the two axial indices in the upper slot `σ`.',
         i1='Sum.inr 0', i2='Sum.inr 2', i3='Sum.inr 1', i4='Sum.inr 2'),
    dict(name='riemann_thetaphirphi', value=V8,
         doc='`R^τ_{φσφ}`, the component that mixes the two axial indices in the upper slot `τ`.',
         i1='Sum.inr 1', i2='Sum.inr 2', i3='Sum.inr 0', i4='Sum.inr 2'),
]

SECTION_D = '''/-!

## D. The spatial components

The principal spatial components are `R^σ_{τστ}`, `R^τ_{στσ}`, `R^σ_{φσφ}`, `R^φ_{σφσ}`,
`R^τ_{φτφ}` and `R^φ_{τφτ}`; their derivative terms are the spatial derivatives of
`Parabolic/ChristoffelDeriv.lean` and their values carry the scale `A² = σ² + τ²`.

-/

'''

SECTION_E = '''/-!

## E. The components that mix the axial indices

The scale `A² = σ² + τ²` couples the two axial coordinates, so two further components,
`R^σ_{φτφ}` and `R^τ_{φσφ}`, do not vanish either.

-/

'''

path = 'PhyslibAlpha/Relativity/General/Metrics/Parabolic/RiemannCurv.lean'
s = open(path, encoding='utf-8').read()

# module documentation updates
s = s.replace('''# Riemann components of the static parabolic metric

The Riemann components of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²` that carry
exactly one time index, in closed form.''',
'''# Riemann components of the static parabolic metric

The Riemann components of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`, in closed
form.''')

s = s.replace('''- `ParabolicMetric.riemann_phiphit` and `riemann_tphitphi` : the `φ` pair,
  `f f'/(2σ)` and `-f'στ²/2`.
''',
'''- `ParabolicMetric.riemann_phiphit` and `riemann_tphitphi` : the `φ` pair,
  `f f'/(2σ)` and `-f'στ²/2`.
- `ParabolicMetric.riemann_thetarthetar`, `riemann_rthetartheta`, `riemann_phirphir`,
  `riemann_rphirphi`, `riemann_phithetaphitheta`, `riemann_thetaphithetaphi` : the six principal
  spatial components.
- `ParabolicMetric.riemann_rphithetaphi` and `riemann_thetaphirphi` : the two components that mix
  the axial indices `τ` and `φ`, which do not vanish because the scale couples the axial
  coordinates.
''')

s = s.replace('''- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`
''',
'''- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`
- D. The spatial components
- E. The components that mix the axial indices
''')

tail = 'end ParabolicMetric\n'
idx = s.rindex(tail)
body = SECTION_D + ''.join(BLOCK % c for c in CASES[:6])
body += SECTION_E + ''.join(BLOCK % c for c in CASES[6:])
s = s[:idx] + body + s[idx:]
open(path, 'w', encoding='utf-8').write(s)
print('ok')
