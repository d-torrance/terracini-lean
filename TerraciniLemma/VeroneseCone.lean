module

public import TerraciniLemma.AlexanderHirschowitzGeneral
public import TerraciniLemma.PolynomialCalculus

/-!
# The Veronese cone as a smooth parametrization, over a normed field

The Alexander–Hirschowitz theorem (`alexanderHirschowitz`) is stated over any field of
characteristic zero, with the tangent space `veroneseTangent n d p` defined as the image of the
formal differential of the cone parametrization `veroneseDeg n d`. Over a nontrivially normed
field the same map is a smooth local parametrization in the sense of Terracini's Lemma
(`LocalParam`, `TerraciniLemma.Core`): its Fréchet derivative is the formal one
(`hasFDerivAt_veroneseDeg`), so the two tangent spaces agree (`tangentSpace_veroneseDegParam`).

So for `𝕜 = ℝ` or `ℂ` the span in the theorem is the image of the derivative of the addition
map `Φ(u) = ∑ᵢ v_d(uᵢ)` (`terraciniLemma_derivative`), which by Terracini's Lemma is the tangent
space to the secant variety `σ_r(v_d(ℙⁿ))` at a general point
(`alexanderHirschowitz_localParam`). When the points fill the ambient space this needs no
hypothesis: the tangent cone to the secant variety then spans the ambient space
(`alexanderHirschowitz_span_tangentConeAt_secantVariety`).

The secant variety here is the closure, in the topology of `𝕜`, of the set of `r`-fold sums of
points of the cone: the cone over `σ_r(v_d(ℙⁿ))`. Over `ℂ` this is the Zariski closure; over `ℝ`
it may be smaller.
-/

@[expose] public section

noncomputable section VeroneseCone

open MvPolynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The differential of `veroneseDeg n d` at `v`, as a continuous linear map. -/
def veroneseDegDerivCLM (n d : ℕ) (v : Fin (n + 1) → 𝕜) :
    (Fin (n + 1) → 𝕜) →L[𝕜] (Sym (Fin (n + 1)) d → 𝕜) :=
  ContinuousLinearMap.pi fun s => mvPolynomialDeriv (veroneseDegPoly n d s) v

/-- It is the formal differential. -/
theorem coe_veroneseDegDerivCLM (n d : ℕ) (v : Fin (n + 1) → 𝕜) :
    (veroneseDegDerivCLM n d v : (Fin (n + 1) → 𝕜) →ₗ[𝕜] (Sym (Fin (n + 1)) d → 𝕜))
      = veroneseDegDeriv n d v := by
  refine LinearMap.ext fun w => funext fun s => ?_
  simp [veroneseDegDerivCLM, mvPolynomialDeriv, veroneseDegDeriv, polyDeriv_apply,
    coordProj_apply]

/-- `veroneseDegDerivCLM n d v` is the Fréchet derivative of `veroneseDeg n d` at `v`. -/
theorem hasFDerivAt_veroneseDeg (n d : ℕ) (v : Fin (n + 1) → 𝕜) :
    HasFDerivAt (veroneseDeg n d) (veroneseDegDerivCLM n d v) v := by
  apply (hasFDerivAt_pi (φ := fun s y => eval y (veroneseDegPoly n d s))
    (φ' := fun s => mvPolynomialDeriv (veroneseDegPoly n d s) v) (x := v)).2
  intro s
  exact hasFDerivAt_eval_mvPolynomial (veroneseDegPoly n d s) v

/-- The local parametrization of the cone over `v_d(ℙⁿ)` at `v_d(v)`. -/
def veroneseDegParam (n d : ℕ) (v : Fin (n + 1) → 𝕜) :
    LocalParam (𝕜 := 𝕜) (𝔸 := Fin (n + 1) → 𝕜)
      (Set.range (veroneseDeg n d)) (veroneseDeg n d v) where
  basePoint := v
  chart := veroneseDeg n d
  chart_eval := rfl
  chart_mem := Filter.Eventually.of_forall fun _ => Set.mem_range_self _
  tangent := veroneseDegDerivCLM n d v
  hasFDerivAt := hasFDerivAt_veroneseDeg n d v

/-- The tangent space of the local parametrization is `veroneseTangent`. -/
theorem tangentSpace_veroneseDegParam (n d : ℕ) (v : Fin (n + 1) → 𝕜) :
    (veroneseDegParam n d v).tangentSpace = veroneseTangent n d v := by
  rw [LocalParam.tangentSpace, veroneseTangent, ← coe_veroneseDegDerivCLM]
  rfl

/-- **The Alexander–Hirschowitz theorem, for the tangent spaces of Terracini's Lemma.** Over a
nontrivially normed field of characteristic zero, for `r` general points, the tangent spaces of
the local parametrizations of the cone over `v_d(ℙⁿ)` are defective if and only if `(n, d, r)` is
one of the exceptions. -/
theorem alexanderHirschowitz_localParam [CharZero 𝕜] (n d r : ℕ) (hd : 1 ≤ d) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1) (fun p =>
      IsDefective (fun k => (veroneseDegParam n d (p k)).tangentSpace) ↔
        IsAHException n d r) := by
  simp_rw [tangentSpace_veroneseDegParam]
  exact alexanderHirschowitz n d r hd

/-- **In the filling range, the tangent cone to the secant variety spans the ambient space** (no
generic-smoothness hypothesis). If
`binom(n+d,d) ≤ r(n+1)` and `(n, d, r)` is not an exception, then for `r` general points the tangent
cone to the secant variety `σ_r` of the cone over `v_d(ℙⁿ)`, at the sum of the points of the cone,
spans the whole ambient space. In the filling case the dimension count of Terracini's Lemma holds
automatically (`span_tangentConeAt_secantVariety_eq_top`), so this follows from
`alexanderHirschowitz` alone. -/
theorem alexanderHirschowitz_span_tangentConeAt_secantVariety [CharZero 𝕜] (n d r : ℕ)
    (hd : 1 ≤ d) (hN : (n + d).choose d ≤ r * (n + 1)) (hexc : ¬ IsAHException n d r) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1) (fun p =>
      Submodule.span 𝕜 (tangentConeAt 𝕜 (secantVariety r (Set.range (veroneseDeg n d)))
        (∑ k, veroneseDeg n d (p k))) = ⊤) :=
  ((alexanderHirschowitz n d r hd).and ForGeneralPoints.ne_zero).mono fun p ⟨h, hp⟩ => by
    have hnd : ¬ IsDefective (fun k => veroneseTangent n d (p k)) := fun hdef => hexc (h.mp hdef)
    unfold IsDefective at hnd
    rw [expectedDim_veroneseTangent hd p hp, min_eq_left hN, not_lt,
      ← finrank_ambient_veroneseDeg (𝕜 := 𝕜)] at hnd
    have htop : ⨆ k, veroneseTangent n d (p k) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm hnd)
    exact span_tangentConeAt_secantVariety_eq_top (fun k => veroneseDeg n d (p k))
      (fun k => veroneseDegParam n d (p k)) (by simp_rw [tangentSpace_veroneseDegParam]; exact htop)

end VeroneseCone
