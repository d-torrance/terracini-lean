module

public import TerraciniLemma.AlexanderHirschowitzCubic
public import TerraciniLemma.AHArith

/-!
# The Alexander–Hirschowitz exceptional cases

The Alexander–Hirschowitz theorem says that `σ_r(v_d(ℙⁿ))` has the expected dimension
`min(N, r(n+1)) - 1` except in the following cases, where it is **defective**:

* `d = 2`, `2 ≤ r ≤ n` (quadrics);
* `(n, d, r) = (2, 4, 5), (3, 4, 9), (4, 4, 14)` (quartics);
* `(n, d, r) = (4, 3, 7)` (cubics).

This file proves that every exceptional case is defective, following Brambilla–Ottaviani, *On
the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra **212** (2008), §2, and the full
theorem for quadrics. (The other direction, that every other case is non-defective, is
`alexanderHirschowitz` in `TerraciniLemma.AlexanderHirschowitzGeneral`.)

* **Squares of forms** (§1). If a nonzero form `F` of degree `e` vanishes at the points, then
  `F²` is a nonzero form of degree `2e` singular at all of them, so the tangent spaces to the
  cone over `v_{2e}` lie in a hyperplane (`finrank_iSup_veroneseTangent_le_of_sq`).
* **Quartics** (§1). Since `r < binom(n+2, 2)`, some nonzero quadric passes through the `r`
  points; square it.
* **Quadrics** (§2), at every configuration of `2 ≤ r ≤ n` nonzero points. The span has
  dimension at most `N - 1`, by the square of a linear form through the points (`r ≤ n`), and at
  most `r(n+1) - 1`, because in degree `2` the differential is symmetric,
  `dv(pᵢ)(pⱼ) = dv(pⱼ)(pᵢ)`, so the tangent vectors satisfy a linear relation
  (`finrank_iSup_veroneseTangent_two_le`). For `r ≥ n + 1` the tangent spaces at the coordinate
  points already fill the ambient space.
* **Cubics** (in `TerraciniLemma.AlexanderHirschowitzCubic`). Seven general points of `ℙ⁴`
  lie on a rational normal quartic, and the cubic hypersurface `σ₂` of that curve is singular
  along it (`ah437_isDefective_general`).

§3 collects everything into `alexanderHirschowitz_exceptions_isDefective`.
-/

@[expose] public section

noncomputable section AlexanderHirschowitz

open MvPolynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### §1 — Squares of forms, and quartics: `(2,4,5)`, `(3,4,9)`, `(4,4,14)` -/

omit [CharZero 𝕜] in
/-- Through any `r < binom(n+e,e)` points of `𝕜^{n+1}` passes a nonzero form of degree `e`: the
`r` evaluation conditions on the `binom(n+e,e)`-dimensional space of forms have a common nonzero
solution. -/
theorem exists_form_through {n e r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜)
    (hr : r < (n + e).choose e) :
    ∃ χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) e → 𝕜), χ ≠ 0 ∧
      ∀ k, χ (veroneseDeg n e (p k)) = 0 := by
  let ev : Module.Dual 𝕜 (Sym (Fin (n + 1)) e → 𝕜) →ₗ[𝕜] (Fin r → 𝕜) :=
    { toFun := fun χ k => χ (veroneseDeg n e (p k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker ev ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rwa [Subspace.dual_finrank_eq, finrank_ambient_veroneseDeg, Module.finrank_fin_fun])
  obtain ⟨χ, hχ, hχ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨χ, hχ0, fun k => congrFun hχ k⟩

/-- **The square of a form is singular where the form vanishes.** If a nonzero form of degree `e`
vanishes at the points `p k`, the tangent spaces to the cone over `v_{2e}(ℙⁿ)` at them span at
most `binom(n+2e,2e) - 1` dimensions. -/
theorem finrank_iSup_veroneseTangent_le_of_sq {n e r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜)
    {χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) e → 𝕜)} (hχ : χ ≠ 0)
    (hp : ∀ k, χ (veroneseDeg n e (p k)) = 0) :
    Module.finrank 𝕜 (⨆ k, veroneseTangent n (e + e) (p k) : Submodule 𝕜 _)
      ≤ (n + (e + e)).choose (e + e) - 1 := by
  obtain ⟨χ₂, hχ₂⟩ := mul_mem_veroneseForms rfl
    (⟨χ, rfl⟩ : veroneseFormOf n e χ ∈ veroneseForms n e) ⟨χ, rfl⟩
  refine finrank_iSup_veroneseTangent_le_of_singular p (χ := χ₂) (P := formPoly χ ^ 2)
    (fun x => ?_) ?_ fun k j => ?_
  · rw [map_pow, eval_formPoly, sq]
    exact congrFun hχ₂ x
  · obtain ⟨x, hx⟩ := exists_apply_veroneseDeg_ne_zero hχ
    refine pow_ne_zero 2 fun h => hx ?_
    rw [← eval_formPoly, h, map_zero]
  · simp [eval_formPoly, hp]

/-- **The quartic bound.** For *any* `r < binom(n+2,2)` points, the tangent spaces to the cone
over `v₄(ℙⁿ)` at their images span at most `binom(n+4,4) - 1` dimensions: they all lie in the
hyperplane dual to `Q²`, where `Q` is a quadric through the points. -/
theorem finrank_iSup_veroneseTangent_quartic_le {n r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜)
    (hr : r < (n + 2).choose 2) :
    Module.finrank 𝕜 (⨆ k, veroneseTangent n 4 (p k) : Submodule 𝕜 _) ≤ (n + 4).choose 4 - 1 := by
  obtain ⟨χ, hχ0, hχp⟩ := exists_form_through p hr
  exact finrank_iSup_veroneseTangent_le_of_sq (e := 2) p hχ0 hχp

/-- **Quartic defectivity.** If `r < binom(n+2,2)` but `binom(n+4,4) ≤ r(n+1)`, then
`σ_r(v₄(ℙⁿ))` is defective at every `r`-tuple of nonzero points. The two inequalities hold
exactly for `(n, r) = (2, 5), (3, 9), (4, 14)`. -/
theorem isDefective_quartic {n r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜) (hp : ∀ k, p k ≠ 0)
    (hr : r < (n + 2).choose 2) (hN : (n + 4).choose 4 ≤ r * (n + 1)) :
    IsDefective (fun k => veroneseTangent n 4 (p k)) :=
  isDefective_of_finrank_le (by norm_num) p hp hN (finrank_iSup_veroneseTangent_quartic_le p hr)

/-- `σ₅(v₄(ℙ²))` is defective at general points (the `(2,4,5)` case). -/
theorem ah245_isDefective_general :
    ForGeneralPoints (𝕜 := 𝕜) 5 3
      (fun p => IsDefective (fun k => veroneseTangent 2 4 (p k))) :=
  ForGeneralPoints.ne_zero.mono fun p hp => isDefective_quartic p hp (by decide) (by decide)

/-- `σ₉(v₄(ℙ³))` is defective at general points (the `(3,4,9)` case). -/
theorem ah349_isDefective_general :
    ForGeneralPoints (𝕜 := 𝕜) 9 4
      (fun p => IsDefective (fun k => veroneseTangent 3 4 (p k))) :=
  ForGeneralPoints.ne_zero.mono fun p hp => isDefective_quartic p hp (by decide) (by decide)

/-- `σ₁₄(v₄(ℙ⁴))` is defective at general points (the `(4,4,14)` case). -/
theorem ah4414_isDefective_general :
    ForGeneralPoints (𝕜 := 𝕜) 14 5
      (fun p => IsDefective (fun k => veroneseTangent 4 4 (p k))) :=
  ForGeneralPoints.ne_zero.mono fun p hp => isDefective_quartic p hp (by decide) (by decide)

/-! ### §2 — Quadrics: `d = 2`, `2 ≤ r ≤ n` -/

omit [CharZero 𝕜] in
/-- In degree `2`, the differential at the monomial `x_c x_d` is `v_c w_d + v_d w_c`. -/
theorem veroneseDegDeriv_two_apply {n : ℕ} (v w : Fin (n + 1) → 𝕜) (c d : Fin (n + 1)) :
    veroneseDegDeriv n 2 v w (Sym2.equivSym _ s(c, d)) = v c * w d + v d * w c := by
  classical
  have hpoly : veroneseDegPoly n 2 (Sym2.equivSym _ s(c, d)) = (X c * X d : MvPolynomial _ 𝕜) := by
    have hval : ((Sym2.equivSym (Fin (n + 1)) s(c, d) : Sym (Fin (n + 1)) 2) :
        Multiset (Fin (n + 1))) = {c, d} := rfl
    simp [veroneseDegPoly, hval]
  show polyDeriv _ v w = _
  rw [hpoly, polyDeriv_apply]
  simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite (eval v), ite_mul,
    Finset.sum_ite_eq]

omit [CharZero 𝕜] in
/-- In degree `2` the differential is symmetric: `dv(v)(w) = dv(w)(v)`. -/
theorem veroneseDegDeriv_two_comm {n : ℕ} (v w : Fin (n + 1) → 𝕜) :
    veroneseDegDeriv n 2 v w = veroneseDegDeriv n 2 w v := by
  funext s
  obtain ⟨z, rfl⟩ := (Sym2.equivSym (Fin (n + 1))).surjective s
  induction z using Sym2.ind with
  | _ c d => rw [veroneseDegDeriv_two_apply, veroneseDegDeriv_two_apply]; ring

omit [CharZero 𝕜] in
/-- **The quadric relation.** In degree `2`, the tangent spaces at `r ≥ 2` nonzero points span
at most `r(n+1) - 1` dimensions: `dv(p₀)(p₁) - dv(p₁)(p₀) = 0` is a linear relation among the
tangent vectors. -/
theorem finrank_iSup_veroneseTangent_two_le {n r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜)
    (hr : 2 ≤ r) (hp : ∀ k, p k ≠ 0) :
    Module.finrank 𝕜 (⨆ k, veroneseTangent n 2 (p k) : Submodule 𝕜 _) ≤ r * (n + 1) - 1 := by
  classical
  set Ψ := ∑ k, veroneseDegDeriv (𝕜 := 𝕜) n 2 (p k) ∘ₗ LinearMap.proj k
  rw [show (⨆ k, veroneseTangent n 2 (p k)) = LinearMap.range Ψ from
    iSup_range_eq_range_sum _]
  have hΨ : ∀ k x, Ψ (Pi.single k x) = veroneseDegDeriv n 2 (p k) x := fun k x => by
    simp [Ψ, Finset.sum_apply, Pi.single_apply, apply_ite (veroneseDegDeriv n 2 _)]
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set w : Fin r → Fin (n + 1) → 𝕜 := Pi.single i₀ (p i₁) - Pi.single i₁ (p i₀)
  have hw : w ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker, map_sub, hΨ, hΨ, veroneseDegDeriv_two_comm, sub_self]
  have hw0 : w ≠ 0 := fun h => hp i₁ (by simpa [w, hne] using congrFun h i₀)
  have hker : 0 < Module.finrank 𝕜 (LinearMap.ker Ψ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hw⟩, by simpa using hw0⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker Ψ
  have hdom : Module.finrank 𝕜 (Fin r → Fin (n + 1) → 𝕜) = r * (n + 1) := by
    simp [Module.finrank_pi_fintype]
  omega

/-- **Quadric defectivity at every configuration** of `2 ≤ r ≤ n` nonzero points. -/
theorem isDefective_quadric {n r : ℕ} (hrn : r ≤ n) (h2r : 2 ≤ r) (p : Fin r → Fin (n + 1) → 𝕜)
    (hp : ∀ k, p k ≠ 0) :
    IsDefective (fun k => veroneseTangent n 2 (p k)) := by
  have h1 := finrank_iSup_veroneseTangent_two_le p h2r hp
  obtain ⟨χ, hχ, hχp⟩ := exists_form_through (e := 1) p (by simp; omega)
  have h2 : Module.finrank 𝕜 (⨆ k, veroneseTangent n 2 (p k) : Submodule 𝕜 _) ≤ (n + 2).choose 2 - 1 :=
    finrank_iSup_veroneseTangent_le_of_sq (e := 1) p hχ hχp
  have hN : 0 < (n + 2).choose 2 := Nat.choose_pos (by omega)
  unfold IsDefective
  rw [expectedDim_veroneseTangent (by norm_num) p hp]
  beta_reduce
  generalize Module.finrank 𝕜 ↥(⨆ k, veroneseTangent n 2 (p k)) = F at h1 h2 ⊢
  generalize hMdef : r * (n + 1) = M at h1 ⊢
  have hM : 2 ≤ M := by rw [← hMdef]; nlinarith
  omega

/-- `σ_r(v₂(ℙⁿ))` is defective at general points for `2 ≤ r ≤ n`. -/
theorem quadric_isDefective_general {n r : ℕ} (hrn : r ≤ n) (h2r : 2 ≤ r) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1)
      (fun p => IsDefective (fun k => veroneseTangent n 2 (p k))) :=
  ForGeneralPoints.ne_zero.mono fun p hp => isDefective_quadric hrn h2r p hp

/-- The tangent spaces at the `n + 1` coordinate points span the ambient space of `v₂(ℙⁿ)`:
`dv(e_a)(e_b)` is the coordinate vector of `x_a x_b`, doubled if `a = b`. -/
theorem iSup_veroneseTangent_two_single_eq_top (n : ℕ) :
    ⨆ j : Fin (n + 1), veroneseTangent n 2 (Pi.single j (1 : 𝕜)) = ⊤ := by
  classical
  have key : ∀ s, Pi.single s (1 : 𝕜) ∈ ⨆ j : Fin (n + 1), veroneseTangent n 2 (Pi.single j 1) := by
    intro s
    obtain ⟨z, rfl⟩ := (Sym2.equivSym (Fin (n + 1))).surjective s
    induction z using Sym2.ind with
    | _ a b =>
    have hv : veroneseDegDeriv (𝕜 := 𝕜) n 2 (Pi.single a 1) (Pi.single b 1)
        = (if a = b then 2 else 1 : 𝕜) • Pi.single (Sym2.equivSym _ s(a, b)) 1 := by
      funext t
      obtain ⟨z, rfl⟩ := (Sym2.equivSym (Fin (n + 1))).surjective t
      induction z using Sym2.ind with
      | _ c d =>
      rw [veroneseDegDeriv_two_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        (Sym2.equivSym (Fin (n + 1))).injective.eq_iff, Sym2.eq_iff]
      split_ifs <;> norm_num at * <;> simp_all
    have hmem : veroneseDegDeriv (𝕜 := 𝕜) n 2 (Pi.single a 1) (Pi.single b 1)
        ∈ ⨆ j : Fin (n + 1), veroneseTangent n 2 (Pi.single j 1) :=
      Submodule.mem_iSup_of_mem a ⟨_, rfl⟩
    rw [hv] at hmem
    have hc : (if a = b then 2 else 1 : 𝕜) ≠ 0 := by split_ifs <;> norm_num
    have := Submodule.smul_mem _ (if a = b then 2 else 1 : 𝕜)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  refine eq_top_iff.mpr fun f _ => ?_
  rw [pi_eq_sum_univ f]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  convert key s using 1
  funext t
  simp [Pi.single_apply, eq_comm]

/-- **Quadric non-defectivity for `r ≥ n + 1` at general points**: at a configuration
containing the `n + 1` coordinate points the tangent spaces already fill the ambient space, and
semicontinuity spreads this to general points. -/
theorem quadric_not_isDefective_general {n r : ℕ} (hr : n + 1 ≤ r) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1)
      (fun p => ¬ IsDefective (fun k => veroneseTangent n 2 (p k))) := by
  -- the coordinate points `e₀, …, eₙ`, repeated cyclically
  let p₀ : Fin r → Fin (n + 1) → 𝕜 := fun k =>
    Pi.single (⟨k % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) 1
  refine forGeneralPoints_not_isDefective (by norm_num) p₀ (fun k => by simp [p₀]) ?_
  have hp₀ : ∀ j : Fin (n + 1), p₀ ⟨j, lt_of_lt_of_le j.2 hr⟩ = Pi.single j 1 := fun j => by
    show Pi.single _ 1 = _
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.2)
  have htop : ⨆ k, veroneseTangent n 2 (p₀ k) = ⊤ :=
    eq_top_iff.mpr ((iSup_veroneseTangent_two_single_eq_top n).symm.le.trans
      (iSup_le fun j => le_iSup_of_le ⟨j, lt_of_lt_of_le j.2 hr⟩ (by rw [hp₀])))
  unfold IsDefective
  rw [htop, finrank_top, finrank_ambient_veroneseDeg, not_lt]
  exact (expectedDim_veroneseTangent_le p₀).trans (min_le_left _ _)

/-- **The Alexander–Hirschowitz theorem for quadrics**: for `r ≥ 1` general points,
`σ_r(v₂(ℙⁿ))` is defective if and only if `2 ≤ r ≤ n`. -/
theorem alexanderHirschowitz_quadric {n r : ℕ} (hr : 1 ≤ r) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1) (fun p =>
      IsDefective (fun k => veroneseTangent n 2 (p k)) ↔ 2 ≤ r ∧ r ≤ n) := by
  by_cases h : 2 ≤ r ∧ r ≤ n
  · exact (quadric_isDefective_general h.2 h.1).mono fun p hp => iff_of_true hp h
  rcases (by omega : r = 1 ∨ n + 1 ≤ r) with rfl | hr'
  · exact ForGeneralPoints.ne_zero.mono fun p hp =>
      iff_of_false (not_isDefective_one (by norm_num) p hp) h
  · exact (quadric_not_isDefective_general hr').mono fun p hp => iff_of_false hp h

/-! ### §3 — All the exceptional cases -/

/-- **The Alexander–Hirschowitz exceptions are defective.** In every exceptional case, the
tangent spaces to the cone over `v_d(ℙⁿ)` at `r` general points are defective, i.e. (by
Terracini's Lemma) `σ_r(v_d(ℙⁿ))` has less than the expected dimension. -/
theorem alexanderHirschowitz_exceptions_isDefective_general {n d r : ℕ}
    (h : IsAHException n d r) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1)
      (fun p => IsDefective (fun k => (veroneseTangent n d (p k)))) := by
  rcases h with ⟨rfl, h2r, hrn⟩ | h | h | h | h
  · exact quadric_isDefective_general hrn h2r
  all_goals
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
  · exact ah245_isDefective_general
  · exact ah349_isDefective_general
  · exact ah4414_isDefective_general
  · exact ah437_isDefective_general

theorem IsAHException.one_le_d {n d r : ℕ} (h : IsAHException n d r) : 1 ≤ d := by
  rcases h with ⟨rfl, -⟩ | h | h | h | h <;> simp_all

/-- **The Alexander–Hirschowitz exceptions are defective at every configuration of nonzero
points**, not just general ones: the generic defect propagates by semicontinuity. -/
theorem alexanderHirschowitz_exceptions_isDefective {n d r : ℕ} (h : IsAHException n d r)
    (p : Fin r → Fin (n + 1) → 𝕜) (hp : ∀ k, p k ≠ 0) :
    IsDefective (fun k => (veroneseTangent n d (p k))) :=
  isDefective_of_forGeneralPoints h.one_le_d (alexanderHirschowitz_exceptions_isDefective_general h)
    p hp

end AlexanderHirschowitz
