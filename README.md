# terracini-lean

A Lean 4 / Mathlib formalization of the **Alexander–Hirschowitz theorem**, the
classification of defective secant varieties of Veronese varieties, together
with **Terracini's Lemma**, which turns the dimension of a secant variety into
the dimension of a span of tangent spaces.

The Alexander–Hirschowitz theorem is proved in full, in every degree and
dimension. The proof follows Brambilla–Ottaviani, with:

- the differential Horace method recast as a statement about spans of moving
  vectors, so that no schemes or limits are needed;
- the finitely many base cases certified by integer rank certificates that are
  computed by Macaulay2 (through [Macaulean](https://github.com/Macaulean/Macaulean))
  and checked by the Lean kernel.

The paper *A formal proof of the Alexander–Hirschowitz theorem*
([aiXiv:261130.000005](https://aixiv.science/abs/aixiv.261130.000005))
describes the formalization.

## The main theorem

```lean
theorem alexanderHirschowitz {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n d r : ℕ) (hd : 1 ≤ d) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1) (fun p =>
      IsDefective (fun k => veroneseTangent n d (p k)) ↔ IsAHException n d r)
```

Here `𝕜` is any field of characteristic zero. In words: for `r` general points of `𝕜^{n+1}`, the tangent spaces
to the cone over the Veronese variety `v_d(ℙⁿ)` at those points span a space of
the expected dimension `min(binom(n+d, d), r(n+1))` unless `(n, d, r)` is one of
the exceptions

- `d = 2` and `2 ≤ r ≤ n` (quadrics),
- `(n, d, r) = (2, 4, 5), (3, 4, 9), (4, 4, 14)` (quartics),
- `(n, d, r) = (4, 3, 7)` (cubics),

and in the exceptions the span is smaller.

- **Ambient space.** The ambient space of `v_d(ℙⁿ)` is
  `Sym (Fin (n+1)) d → 𝕜`, one coordinate per monomial of degree `d`.
- **The tangent spaces.** `veroneseTangent n d p` is the tangent space to the
  cone at `v_d(p)`: the image of the differential of `v ↦ (∏_{i ∈ s} vᵢ)_s`,
  computed from formal partial derivatives (`TerraciniLemma.VeroneseDegree`).
  Over a normed field such as `ℝ` or `ℂ` this is the tangent space of the local
  parametrization in Terracini's Lemma (`tangentSpace_veroneseDegParam`), and
  `alexanderHirschowitz_localParam` restates the theorem in that form.
- **`IsDefective`** says that the span falls short of the expected dimension
  (`TerraciniLemma.Defect`).
- **`ForGeneralPoints r m P`** says that `P` holds for every `r`-tuple of points
  of `𝕜^m` off the zero locus of some nonzero polynomial in their coordinates
  (`TerraciniLemma.Semicontinuity`).

The forms of degree `d` singular at the points (`singularForms`) are the
annihilator of this span, so the two dimensions add up to `binom(n+d, d)`
(`finrank_iSup_veroneseTangent_add_finrank_singularForms`), and
`alexanderHirschowitz_interpolation` states the theorem in its original form:
for general points, the forms singular at all of them have dimension
`max(binom(n+d, d) - r(n+1), 0)` unless `(n, d, r)` is an exception.

By Terracini's Lemma, this span is the tangent space to the secant variety
`σ_r(v_d(ℙⁿ))` at a general point. So the theorem says that `σ_r(v_d(ℙⁿ))` has
the expected dimension exactly outside the exceptions. Equivalently, `r` general
double points impose independent conditions on forms of degree `d`. In this
project's coordinates a tangent vector at `p` *is* such a condition,
`F ↦ ∂_v F(p)`.

The exceptions are also proved defective at *every* configuration of nonzero
points, not just general ones (`alexanderHirschowitz_exceptions_isDefective`).

`#print axioms alexanderHirschowitz` reports only `propext`,
`Classical.choice` and `Quot.sound`. There are no `sorry`s in the project.

## How the proof goes

**The exceptions** (`AlexanderHirschowitz`, `AlexanderHirschowitzCubic`,
`VeroneseForms`). The singular-form bound: if a nonzero form of degree `d` is
singular at the points (its formal partial derivatives vanish there), the
tangent spaces lie in a hyperplane.

- *Quartics:* the square of a quadric through the points is such a form.
- *Quadrics:* the square of a linear form through the `r ≤ n` points bounds the
  span by `N - 1`, and in degree `2` the differential is symmetric,
  `dv(pᵢ)(pⱼ) = dv(pⱼ)(pᵢ)`, which is a linear relation among the tangent
  vectors and bounds it by `r(n+1) - 1`. This works at every configuration of
  nonzero points.
- *`(4, 3, 7)`:* seven general points of `ℙ⁴` lie on a rational normal quartic,
  whose secant variety is a cubic hypersurface (a Hankel determinant) singular
  along it. An explicit change of coordinates sends the curve to the moment
  curve, and the chain rule for a linear change of variables
  (`TerraciniLemma.PolyDeriv`) computes the partial derivatives.

**Semicontinuity** (`Semicontinuity`, `VeroneseDegree`). Ranks of matrices of
polynomials are lower semicontinuous, so a lower bound at one explicit
configuration holds at general points. Upper bounds at general points hold
everywhere.

**Cubics** (`CubicLattice`, `CubicInduction`, `CubicBaseCases`,
`CubicInductionMain`, `AlexanderHirschowitzCubicGeneral`). This is the
Brambilla–Ottaviani three-level induction, in the linear-algebra form of
Torrance–Vannieuwenhoven (Example 4.9).

- Points are specialized to a lattice of coordinate subspaces.
- A specialization step (Pascal's rule) and a trace step (Grassmann's formula
  along an embedding that skips a block of coordinates) give two chains of lower
  bounds.
- The chains start from base cases proved by rank certificates
  (`CubicCertificates/`). Projective spaces of dimension `n ≤ 4` are certified
  directly.

**Degree `d ≥ 4`.** These cases are proved by induction on `(n, d)`, starting
from `ℙ⁰`, `ℙ¹`, quadrics and cubics.

- *The differential Horace lemma* (`DifferentialHorace`). For vectors
  `b_j(t)` moving along a polynomial path, consider the first-order terms of the
  relations between the `b_j(0)` and a fixed subspace `W`:
  `D = {∑ c_j b_j'(0) : ∑ c_j b_j(0) ∈ W}`. Then for general `t`,
  `dim (W + span b(t)) ≥ dim (W + span b(0) + D)`. The limit is taken by
  semicontinuity of rank in `t`. This replaces the curvilinear lemma and the
  limits of curvilinear schemes in Chandler's version of the method.
- *The Horace step* (`AHStep`). Split the ambient space along the hyperplane
  `H = {x₀ = 0}` with the residual map (`φ ↦ φ(x₀ · _)`, which divides a form
  by `x₀`). Then move `ε` points of `H` off it along `γᵢ + t e₀`.
  - `horace_step`: for general `t`, the span is at least the trace on `H` plus
    the residual one degree lower.
  - `AHHolds.horace` and `AHHolds.step`: Brambilla–Ottaviani's Theorems 4.1
    and 6.4. `AH_{n,d+2}(u)`, `AH_{n+1,d+1}(k-u)` and `AH_{n+1,d}(k-u-ε)` give
    `AH_{n+1,d+2}(k)`, with no case split on `k`.
  - Moving points onto `H` uses that linear changes of coordinates act on the
    Veronese cone (`VeroneseLinear`).
- *The arithmetic* (`AHArith`, Brambilla–Ottaviani's Lemma 6.3). The step's
  hypotheses hold for the standard choice of `u` and `ε`, and none of its inputs
  is exceptional. This is proved symbolically for `n ≥ 9` or `d ≥ 9`, and checked
  by the kernel for smaller `(n, d)`.
- *The induction* (`AlexanderHirschowitzGeneral`). Only two numbers of points
  need proving for each `(n, d)`: `⌊N/(n+1)⌋` and `⌈N/(n+1)⌉`. The remaining
  cases are:
  - the neighbours of the three quartic exceptions;
  - quartics in `ℙ⁷`, with `u = 30`, as in Brambilla–Ottaviani;
  - sextics in `ℙ²`.

  These use explicit Horace steps. Quartics in `ℙ⁵` need the exceptional case
  `(4, 4, 14)` along every route, so `AH_{5,4}(21)` is a rank certificate
  (`AHCertificates/`, via `DegreeCertificate`).

## Terracini's Lemma

`TerraciniLemma.Core` works with the affine cone `X̂ ⊆ E` over a variety
`X ⊂ ℙ(E)`, its secant variety `σ̂_r(X̂)`, and local smooth parametrizations
(`LocalParam`). The derivative of the addition map `Φ(u) = ∑ fᵢ(uᵢ)` has image
`T_{v₁}X̂ + ⋯ + T_{vᵣ}X̂`, and this image lies in the span of Mathlib's tangent
cone to `σ̂_r(X̂)` at `∑ vᵢ`.

The lemma itself (`terraciniLemma_tangentCone`) takes one hypothesis: the
dimension count from generic smoothness of `Φ`, which is not in Mathlib. (The
linear algebra that turns the two inclusions into an equality is
`eq_iSup_tangentSpace_of_finrank_le`.) When
the tangent spaces span `E`, it holds automatically
(`span_tangentConeAt_secantVariety_eq_top`). `TerraciniLemma.Projective`
descends the statement to `ℙ(E)`.

The Alexander–Hirschowitz theorem above is stated directly about spans of
tangent spaces. It does not depend on this hypothesis. In the filling range
(`binom(n+d, d) ≤ r(n+1)`, not an exception) the hypothesis holds automatically,
so the tangent cone to the secant variety spans the ambient space with no
hypothesis (`alexanderHirschowitz_span_tangentConeAt_secantVariety`). The secant variety is
the closure, in the topology of `𝕜`, of the `r`-fold sums of points of the cone:
over `ℂ` this is the Zariski closure, over `ℝ` it may be smaller.

Google DeepMind's
[PaperLib](https://github.com/google-deepmind/formal-papers) proves a more
general Terracini's Lemma, without this hypothesis
([`ProjectiveEmbeddings/Terracini.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/ProjectiveEmbeddings/Terracini.lean)).
It works algebraically: `X` is any irreducible projective variety over a field
of characteristic zero, tangent spaces are Zariski tangent spaces, and generic
smoothness is proved. It also has secant defectivity and the
Chiantini–Ciliberto criterion, but not the Alexander–Hirschowitz theorem.

Worked examples:
- **`RationalNormalCurves`:** the parabola and the twisted cubic.
- **`Segre`:** the Segre quadric `ℙ¹ × ℙ¹ ⊂ ℙ³` and the defective threefold
  `ℙ¹ × ℙ¹ × ℙ¹ ⊂ ℙ⁷`.
- **`EllipticCurve`:** the curve `y² = x³ + 1`, with charts from the implicit
  function theorem.
- **`PolynomialCalculus`:** the bridge between formal and Fréchet derivatives of
  polynomials that these examples use.
- **`ExampleDefects`:** non-defectivity of the examples for every `r ≥ 2`.

The curve and Segre examples work in affine charts rather than cones. Their
module docstrings explain what that changes. The Alexander–Hirschowitz theorem
does not depend on the examples.

## Rank certificates

The base cases need lower bounds on the ranks of explicit integer matrices,
some of size `166 × 166`.

The certificate machinery is part of
[Macaulean](https://github.com/Macaulean/Macaulean) (see its
`docs/rank-certificates.md`); this project requires it through the
`MacauleanMathlib` package.

- **Certificate format.** A certificate consists of a square minor, given by
  row and column indices, a prime `p = 2³¹ - 1`, and a matrix `B` with
  `B · minor ≡ 1 (mod p)`. Then the minor's determinant is nonzero, so the
  matrix has full rank over every field of characteristic zero
  (`RankCertificate.le_rank_of_check`, in `MacauleanMathlib`).
- **Computing them.** Macaulean's server computes the certificates with
  Macaulay2 (its `rankCertificate` method), and `Generator/` chooses the points,
  calls `Macaulay2.rankCertificate`, and writes the certificates with
  `RankCertificate.Cert.toLean` to `TerraciniLemma/CubicCertificates/` and
  `TerraciniLemma/AHCertificates/`.
- **The matrices.** `TerraciniLemma.CertificateMatrices` defines the integer
  matrices of tangent vectors that the certificates are checked against. It
  imports only Macaulean's checker (`RankCertificate.Basic`), so the
  certificate files are not rebuilt when the rest of the project changes.
  `CubicBaseCases` and `DegreeCertificate` relate the matrices to tangent
  spaces.
- **Trust.** Neither Macaulay2 nor its output is trusted: each certificate is
  checked by `decide +kernel` (the kernel, with its GMP-backed arithmetic on
  natural numbers, is the trusted base; `native_decide` is not used). Building
  the project does not need Macaulay2. `TerraciniLemmaTest` checks that the
  kernel rejects corrupted versions of a real certificate.
- **Memory.** The kernel keeps every intermediate term of a declaration, so each
  check is split into chunks of rows of `B`, one declaration each. Each
  certificate file also imports the previous one, so that Lake checks them one
  at a time. A full build peaks at about 5 GB of memory.

To regenerate the certificates, with Macaulay2 installed:

```sh
lake exe certificates            # every job
lake exe certificates cubicB1t6  # one job, by name
```

## Building

```sh
lake exe cache get   # Mathlib's prebuilt oleans
lake build
```

The toolchain is Lean `v4.35.0` with Mathlib `v4.35.0` (see `lean-toolchain` and
`lakefile.lean`). Macaulean comes in through `MacauleanMathlib`; building the
project builds only Macaulean's certificate checker, not the rest of Macaulean,
and does not need Macaulay2. Most of a cold build goes to the kernel checks of
the certificates, which run one at a time: about 15 minutes on an Apple M5 Pro.
GitHub Actions builds every push and pull request
(`.github/workflows/build.yml`).

## Files

`TerraciniLemma.lean` imports everything and lists the main results.

| Files | Contents |
|---|---|
| `Core`, `Projective`, `Defect` | Terracini's Lemma; the projective form; expected dimension and `IsDefective` |
| `PolynomialCalculus`, `RationalNormalCurves`, `Segre`, `EllipticCurve`, `ExampleDefects` | worked examples of Terracini's Lemma |
| `PolyDeriv` | the differential of a polynomial, algebraically; the chain rule for linear changes of variables |
| `VeroneseDegree`, `VeroneseForms`, `VeroneseLinear` | the Veronese cone and its tangent spaces; forms and the singular-form bound; linear changes of coordinates |
| `VeroneseCone` | over a normed field, the cone as a `LocalParam`, and the theorem in that form |
| `Semicontinuity` | `HoldsGenerically`, `ForGeneralPoints`, semicontinuity of rank |
| `AlexanderHirschowitz`, `AlexanderHirschowitzCubic` | the exceptions are defective; the full theorem for quadrics |
| `CubicLattice`, `CubicInduction`, `CubicBaseCases`, `CubicInductionMain`, `AlexanderHirschowitzCubicGeneral` | the theorem for cubics |
| `DifferentialHorace`, `AHStep`, `AHArith`, `AlexanderHirschowitzGeneral` | the theorem in every degree |
| `CertificateMatrices`, `DegreeCertificate`, `CubicCertificates/`, `AHCertificates/` | the matrices of the base cases, their meaning, and the generated certificates |
| `Generator/`, `m2/` | the certificate generator (`lake exe certificates`), and the shim that lets Macaulean's client find its Macaulay2 package |

## How to cite

```bibtex
@misc{Torrance_A_formal_proof_2026,
author = {Torrance, Douglas A.},
title = {{A formal proof of the Alexander–Hirschowitz theorem}},
url = {https://aixiv.science/abs/aixiv.261130.000005},
year = {2026}
}
```

## References

- J. Alexander and A. Hirschowitz, *Polynomial interpolation in several
  variables*, J. Algebraic Geom. **4** (1995), no. 2, 201–222.
- M. C. Brambilla and G. Ottaviani, *On the Alexander–Hirschowitz theorem*,
  J. Pure Appl. Algebra **212** (2008), 1229–1251.
  [arXiv:math/0701409](https://arxiv.org/abs/math/0701409)
- K. Chandler, *A brief proof of a maximal rank theorem for generic double
  points in projective space*, Trans. Amer. Math. Soc. **353** (2001), no. 5,
  1907–1920.
- D. A. Torrance and N. Vannieuwenhoven, *All secant varieties of the Chow
  variety are nondefective for cubics and quaternary forms*, Trans. Amer. Math.
  Soc. **374** (2021), no. 7, 4815–4838.
  [arXiv:2005.12436](https://arxiv.org/abs/2005.12436)
- A. Terracini, *Sulle V_k per cui la varietà degli S_h (h+1)-seganti ha
  dimensione minore dell'ordinario*, Rend. Circ. Mat. Palermo **31** (1911),
  392–396.
