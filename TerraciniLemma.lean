module

public import TerraciniLemma.Core
public import TerraciniLemma.PolynomialCalculus
public import TerraciniLemma.Projective
public import TerraciniLemma.Defect
public import TerraciniLemma.RationalNormalCurves
public import TerraciniLemma.Segre
public import TerraciniLemma.EllipticCurve
public import TerraciniLemma.ExampleDefects
public import TerraciniLemma.PolyDeriv
public import TerraciniLemma.Semicontinuity
public import TerraciniLemma.VeroneseDegree
public import TerraciniLemma.VeroneseForms
public import TerraciniLemma.VeroneseLinear
public import TerraciniLemma.AlexanderHirschowitzCubic
public import TerraciniLemma.AlexanderHirschowitz
public import TerraciniLemma.CertificateMatrices
public import TerraciniLemma.DegreeCertificate
public import TerraciniLemma.CubicLattice
public import TerraciniLemma.CubicInduction
public import TerraciniLemma.CubicBaseCases
public import TerraciniLemma.CubicInductionMain
public import TerraciniLemma.AlexanderHirschowitzCubicGeneral
public import TerraciniLemma.DifferentialHorace
public import TerraciniLemma.AHStep
public import TerraciniLemma.AHArith
public import TerraciniLemma.AlexanderHirschowitzGeneral
public import TerraciniLemma.VeroneseCone

/-!
# Terracini's Lemma and the Alexander–Hirschowitz theorem

## Terracini's Lemma

Terracini's Lemma (1911) describes the tangent space to the `r`-th secant variety `σᵣ(X)` of a
projective variety `X ⊂ ℙ^N` at a general point: for general points `p₁, …, pᵣ ∈ X` and a
general point `p` of their span, `T_p σᵣ(X) = ⟨T_{p₁}X, …, T_{pᵣ}X⟩`.

* `TerraciniLemma.Core` — secant varieties of affine cones, smooth local parametrizations
  (`LocalParam`), the derivative of the addition map `Φ(u) = ∑ᵢ fᵢ(uᵢ)`
  (`terraciniLemma_derivative`), and Terracini's Lemma (`terraciniLemma_tangentCone`), with one
  hypothesis: the dimension count from generic smoothness (`hgeneric`), which is not in Mathlib.
* `TerraciniLemma.Projective` — the projective form.
* `TerraciniLemma.Defect` — expected dimension and defect of a family of subspaces.
* `TerraciniLemma.PolynomialCalculus`, `TerraciniLemma.RationalNormalCurves`,
  `TerraciniLemma.Segre`, `TerraciniLemma.EllipticCurve`, `TerraciniLemma.ExampleDefects` —
  worked examples: the parabola and twisted cubic, the Segre quadric and the defective Segre
  threefold, and the curve `y² = x³ + 1` with charts from the implicit function theorem.

## The Alexander–Hirschowitz theorem

`alexanderHirschowitz`: over any field of characteristic zero, for `r` general points of
`𝕜^{n+1}`, the tangent spaces to the cone over `v_d(ℙⁿ)` are defective if and only if
`(n, d, r)` is one of the exceptions (`IsAHException`): `d = 2, 2 ≤ r ≤ n`, or
`(2,4,5), (3,4,9), (4,4,14), (4,3,7)`.

* `TerraciniLemma.PolyDeriv` — the differential of a polynomial, algebraically, and the chain
  rule for linear changes of variables.
* `TerraciniLemma.Semicontinuity` — `ForGeneralPoints`, and semicontinuity of the rank of a
  matrix of polynomials.
* `TerraciniLemma.VeroneseDegree` — the cone over `v_d(ℙⁿ)` and its tangent spaces
  (`veroneseTangent`); semicontinuity for tangent spans.
* `TerraciniLemma.VeroneseForms` — forms on the cone, and the singular-form bound.
* `TerraciniLemma.VeroneseLinear` — linear changes of coordinates act on the cone.
* `TerraciniLemma.AlexanderHirschowitz`, `TerraciniLemma.AlexanderHirschowitzCubic` — the
  exceptions are defective (at every configuration of nonzero points), and the theorem for
  quadrics.
* `TerraciniLemma.CubicLattice`, `TerraciniLemma.CubicInduction`,
  `TerraciniLemma.CubicBaseCases`, `TerraciniLemma.CubicInductionMain`,
  `TerraciniLemma.AlexanderHirschowitzCubicGeneral` — cubics, by the Brambilla–Ottaviani
  three-level induction in the form of Torrance–Vannieuwenhoven.
* `TerraciniLemma.DifferentialHorace`, `TerraciniLemma.AHStep`, `TerraciniLemma.AHArith`,
  `TerraciniLemma.AlexanderHirschowitzGeneral` — the differential Horace lemma as a statement
  about spans of moving vectors, the Horace step, its arithmetic, and the induction on `(n, d)`.
* `TerraciniLemma.CertificateMatrices`, `TerraciniLemma.DegreeCertificate`,
  `TerraciniLemma.CubicCertificates`, `TerraciniLemma.AHCertificates` — the base cases, by rank
  certificates computed by Macaulay2 through Macaulean and checked by the kernel.
* `TerraciniLemma.VeroneseCone` — over a normed field, the cone parametrization is a
  `LocalParam` with the same tangent spaces, so the theorem applies to the tangent spaces of
  Terracini's Lemma (`alexanderHirschowitz_localParam`).

## Main results

| Result | Statement |
|---|---|
| `alexanderHirschowitz` | the Alexander–Hirschowitz theorem, over any field of characteristic zero |
| `alexanderHirschowitz_interpolation` | the same, in the original form: general double points impose independent conditions on forms |
| `finrank_iSup_veroneseTangent_add_finrank_singularForms` | the span of the tangent spaces and the forms singular at the points have complementary dimensions |
| `alexanderHirschowitz_localParam` | the same, for the tangent spaces of `LocalParam`s over a normed field |
| `alexanderHirschowitz_span_tangentConeAt_secantVariety` | in the filling range, the tangent cone to the secant variety spans the ambient space (no hypotheses) |
| `alexanderHirschowitz_exceptions_isDefective` | the exceptions are defective at every configuration of nonzero points |
| `alexanderHirschowitz_quadric` | quadrics: defective iff `2 ≤ r ≤ n` |
| `alexanderHirschowitz_cubic` | cubics: defective iff `(n, r) = (4, 7)` |
| `differentialHorace` | the differential Horace lemma |
| `AHHolds.step` | the inductive step (Brambilla–Ottaviani, Theorem 6.4) |
| `terraciniLemma_tangentCone` | Terracini's Lemma, given the generic-smoothness dimension count |
| `span_tangentConeAt_secantVariety_eq_top` | if the tangent spaces span, so does the tangent cone to `σᵣ(X̂)` (no hypotheses) |

There are no `sorry`s. The Alexander–Hirschowitz theorem depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`; it is stated about spans of tangent spaces and
does not depend on the generic-smoothness hypothesis of Terracini's Lemma.

## References

- A. Terracini, *Sulle vₖ per cui la varietà degli Sₕ (h+1)-secanti ha dimensione minore
  dell'ordinario*, Rend. Circ. Mat. Palermo **31** (1911), 392–396.
- J. Alexander and A. Hirschowitz, *Polynomial interpolation in several variables*,
  J. Algebraic Geom. **4** (1995), 201–222.
- M. C. Brambilla and G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl.
  Algebra **212** (2008), 1229–1251.
- D. A. Torrance and N. Vannieuwenhoven, *All secant varieties of the Chow variety are
  nondefective for cubics and quaternary forms*, Trans. Amer. Math. Soc. **374** (2021),
  4815–4838.
-/
