module

public import TerraciniLemma.Defect
public import TerraciniLemma.RationalNormalCurves
public import TerraciniLemma.Segre
public import TerraciniLemma.EllipticCurve

/-!
# Non-defectivity of the worked examples

`parabola_terracini`, `segre_terracini` and `elliptic_terracini` show that the tangent spaces at
two points already fill the ambient space. By `not_isDefective_of_sup_eq_top`, any family of
tangent spaces containing those two is non-defective.

This file is kept apart from `TerraciniLemma.Defect`, so that the Alexander–Hirschowitz theorem
does not depend on the examples.
-/

@[expose] public section

noncomputable section ExtendedExamples

variable {𝕜 : Type*}

/-- **`σ_r(v₂(ℙ¹))` is non-defective for every `r ≥ 2`.** If two members of a family `S` of
tangent spaces in `𝕜²` are the tangent lines to the parabola at `(t₁,t₁²)` and `(t₂,t₂²)`
(`t₁ ≠ t₂`), then `S` is non-defective — these two tangent lines already span `𝕜²`
(`parabola_terracini`), so adding any further points cannot create a defect. -/
theorem parabola_not_isDefective [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {t₁ t₂ : 𝕜} (h : t₁ ≠ t₂)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Submodule 𝕜 (𝕜 × 𝕜))
    {i₀ i₁ : ι}
    (h₀ : S i₀ = (parabolaParamPair t₁ t₂ 0).tangentSpace)
    (h₁ : S i₁ = (parabolaParamPair t₁ t₂ 1).tangentSpace) :
    ¬ IsDefective S := by
  apply not_isDefective_of_sup_eq_top S (i₀ := i₀) (i₁ := i₁)
  rw [h₀, h₁, parabola_terracini t₁ t₂ h, iSup_fin_two]

/-- **`σ_r(ℙ¹ × ℙ¹ ⊂ ℙ³)` is non-defective for every `r ≥ 2`.** If two members of a family `S`
of tangent spaces in `𝕜³` are the tangent planes to the Segre quadric at `segre p₁` and
`segre p₂` (`p₁ ≠ p₂`), then `S` is non-defective — these two tangent planes already span `𝕜³`
(`segre_terracini`), so adding any further points cannot create a defect. -/
theorem segre_not_isDefective [NontriviallyNormedField 𝕜]
    {p₁ p₂ : 𝕜 × 𝕜} (h : p₁ ≠ p₂)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Submodule 𝕜 (𝕜 × 𝕜 × 𝕜))
    {i₀ i₁ : ι}
    (h₀ : S i₀ = (segreParamPair p₁ p₂ 0).tangentSpace)
    (h₁ : S i₁ = (segreParamPair p₁ p₂ 1).tangentSpace) :
    ¬ IsDefective S := by
  apply not_isDefective_of_sup_eq_top S (i₀ := i₀) (i₁ := i₁)
  rw [h₀, h₁, segre_terracini p₁ p₂ h, iSup_fin_two]

/-- **`σ_r(y² = x³ + 1)` is non-defective for every `r ≥ 2`.** If two members of a family `S`
of tangent spaces in `𝕜²` (modeled as `Fin 2 → 𝕜`) are the tangent lines to the elliptic curve
at `(0,1)` and `(2,3)`, then `S` is non-defective — these two tangent lines already span `𝕜²`
(`elliptic_terracini`), so adding any further points cannot create a defect. -/
theorem elliptic_not_isDefective [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Submodule 𝕜 (Fin 2 → 𝕜))
    {i₀ i₁ : ι}
    (h₀ : S i₀ = (ellipticParamPair (𝕜 := 𝕜) 0).tangentSpace)
    (h₁ : S i₁ = (ellipticParamPair (𝕜 := 𝕜) 1).tangentSpace) :
    ¬ IsDefective S := by
  apply not_isDefective_of_sup_eq_top S (i₀ := i₀) (i₁ := i₁)
  rw [h₀, h₁, elliptic_terracini, iSup_fin_two]

end ExtendedExamples
