module

public import TerraciniLemma.PolyDeriv
public import TerraciniLemma.Defect
public import TerraciniLemma.Semicontinuity
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Sym.Card

/-!
# The cone over the Veronese variety `v_d(ℙⁿ) ⊂ ℙ^N`, and its tangent spaces

The ambient space of `v_d(ℙⁿ)` is `Sym (Fin (n+1)) d → 𝕜`, one coordinate per monomial of
degree `d` in `n + 1` variables (a size-`d` multiset of variable indices). By
`Sym.card_sym_eq_choose` it has dimension `binom(n+d, d) = N + 1`.

The cone over `v_d(ℙⁿ)` is the image of `veroneseDeg n d : 𝕜^{n+1} → (Sym (Fin (n+1)) d → 𝕜)`,
`v ↦ (∏_{i ∈ s} vᵢ)_s`, and its tangent space at `v_d(p)` is the image of the differential
`veroneseDegDeriv n d p`, computed from the formal partial derivatives of the monomials
(`veroneseTangent n d p`). Everything is algebraic and works over any field of characteristic
zero. Over a normed field these are the Fréchet derivative and the tangent space of a local
parametrization in the sense of Terracini's Lemma (`TerraciniLemma.VeroneseCone`).

* §A — the ambient space and the cone;
* §B — the differential, in closed form;
* §C — at a nonzero point the tangent space has dimension `n + 1`;
* §E — semicontinuity: the tangent span at `r` points is the column space of a matrix of
  polynomials in their coordinates, so lower bounds at one configuration hold at general points,
  and upper bounds at general points hold everywhere.
-/

@[expose] public section

noncomputable section VeroneseDegree

open MvPolynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### §A — Ambient space -/

/-- The monomial `∏ᵢ Xᵢ`, indexed by the multiset `s` of variable indices (with multiplicity),
whose common evaluation map `𝕜^{n+1} → (Sym (Fin (n+1)) d → 𝕜)` parametrizes the affine cone
over the degree-`d` Veronese `v_d(ℙⁿ)`. -/
def veroneseDegPoly (n d : ℕ) (s : Sym (Fin (n + 1)) d) : MvPolynomial (Fin (n + 1)) 𝕜 :=
  (Multiset.map X s.val).prod

/-- The cone parametrization `v ↦ (∏ᵢ vᵢ)_{i ∈ s}`, viewed as a map
`𝕜^{n+1} → (Sym (Fin (n+1)) d → 𝕜)`. -/
def veroneseDeg (n d : ℕ) (v : Fin (n + 1) → 𝕜) (s : Sym (Fin (n + 1)) d) : 𝕜 :=
  eval v (veroneseDegPoly n d s)

omit [CharZero 𝕜] in
/-- The ambient space `Sym (Fin (n+1)) d → 𝕜` has dimension `(n+d).choose d`, matching
`binom(n+d,d) = N + 1` for `v_d(ℙⁿ) ⊂ ℙ^N`. -/
theorem finrank_ambient_veroneseDeg (n d : ℕ) :
    Module.finrank 𝕜 (Sym (Fin (n + 1)) d → 𝕜) = (n + d).choose d := by
  rw [Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-! ### §B — Derivative, in closed form -/

omit [CharZero 𝕜] in
private theorem eval_multisetMapProdX (n : ℕ) (s : Multiset (Fin (n + 1))) (v : Fin (n + 1) → 𝕜) :
    eval v (Multiset.map X s).prod = (Multiset.map v s).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl (fun i _ => eval_X i)

omit [CharZero 𝕜] in
/-- The `k`-th partial derivative of `∏_{i ∈ s} Xᵢ`, evaluated at `v`, is `(count of k in s)`
times the product of `v i` over the multiset `s` with one copy of `k` removed. -/
theorem eval_pderiv_multisetMapProdX (n : ℕ) (s : Multiset (Fin (n + 1)))
    (v : Fin (n + 1) → 𝕜) (k : Fin (n + 1)) :
    eval v (pderiv k (Multiset.map X s).prod : MvPolynomial (Fin (n + 1)) 𝕜)
      = (s.count k) * (Multiset.map v (s.erase k)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s' ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, pderiv_mul, map_add, map_mul, map_mul,
      eval_multisetMapProdX, eval_X, ih, Multiset.count_cons]
    simp only [pderiv_X, Pi.single_apply, apply_ite (eval v), map_zero, map_one]
    by_cases hak : a = k
    · subst hak
      rw [Multiset.erase_cons_head, ite_eq_left rfl, ite_eq_left rfl]
      rcases Nat.eq_zero_or_pos (s'.count a) with h0 | hpos
      · simp [h0]
      · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hpos)
        rw [ht, Multiset.map_cons, Multiset.prod_cons, Multiset.erase_cons_head,
          Multiset.count_cons_self]
        push_cast
        ring
    · rw [Multiset.erase_cons_tail s' hak, Multiset.map_cons, Multiset.prod_cons,
        ite_eq_right hak, ite_eq_right (Ne.symm hak)]
      push_cast
      ring

/-- The differential of `veroneseDeg n d` at `v`: coordinatewise, the differential of the
monomial `∏_{i ∈ s} Xᵢ`. -/
def veroneseDegDeriv (n d : ℕ) (v : Fin (n + 1) → 𝕜) :
    (Fin (n + 1) → 𝕜) →ₗ[𝕜] (Sym (Fin (n + 1)) d → 𝕜) :=
  LinearMap.pi fun s => polyDeriv (veroneseDegPoly n d s) v

omit [CharZero 𝕜] in
/-- The tangent space to the cone over `v_d(ℙⁿ)` at `v_d(v)`: the image of the differential. -/
def veroneseTangent (n d : ℕ) (v : Fin (n + 1) → 𝕜) : Submodule 𝕜 (Sym (Fin (n + 1)) d → 𝕜) :=
  LinearMap.range (veroneseDegDeriv n d v)

omit [CharZero 𝕜] in
/-- Closed form for `veroneseDegDeriv n d v dv`, evaluated at `s`, as an explicit sum over
variable indices `k`. -/
theorem veroneseDegDeriv_apply (n d : ℕ) (v dv : Fin (n + 1) → 𝕜) (s : Sym (Fin (n + 1)) d) :
    veroneseDegDeriv n d v dv s
      = ∑ k : Fin (n + 1), (s.val.count k : 𝕜) * (Multiset.map v (s.val.erase k)).prod * dv k := by
  simp only [veroneseDegDeriv, LinearMap.pi_apply, polyDeriv_apply, veroneseDegPoly,
    eval_pderiv_multisetMapProdX]

/-- The element of `Sym (Fin (n+1)) d` (for `1 ≤ d`) consisting of one copy of `j` and `d - 1`
copies of `a`. -/
def veroneseDegElt (n d : ℕ) (hd : 1 ≤ d) (a j : Fin (n + 1)) : Sym (Fin (n + 1)) d :=
  ⟨j ::ₘ Multiset.replicate (d - 1) a, by
    rw [Multiset.card_cons, Multiset.card_replicate]; omega⟩

theorem veroneseDegElt_val (n d : ℕ) (hd : 1 ≤ d) (a j : Fin (n + 1)) :
    (veroneseDegElt n d hd a j).val = j ::ₘ Multiset.replicate (d - 1) a := rfl

/-! ### §C — `r` points, tangent space dimension `n+1` -/

/-- Closed form for `veroneseDegDeriv n d v dv` at the monomial `X_a^d`, for arbitrary `v`
(not just `Pi.single a 1`). -/
theorem veroneseDegDeriv_apply_replicate' (n d : ℕ) (hd : 1 ≤ d) (a : Fin (n + 1))
    (v dv : Fin (n + 1) → 𝕜) :
    veroneseDegDeriv n d v dv (Sym.replicate d a) = (d : 𝕜) * (v a) ^ (d - 1) * dv a := by
  rw [veroneseDegDeriv_apply, Finset.sum_eq_single a]
  · rw [Sym.val_replicate, Multiset.count_replicate, ite_eq_left rfl]
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Multiset.replicate_succ, Multiset.erase_cons_head, Multiset.map_replicate,
      Multiset.prod_replicate]
    simp
  · intro k _ hk
    rw [Sym.val_replicate, Multiset.count_replicate, ite_eq_right (Ne.symm hk)]
    push_cast
    ring
  · simp

/-- If `v ≠ 0`, `veroneseDegDeriv n d v` is injective: pick `a` with `v a ≠ 0`; the monomial
`X_a^d` forces `dv a = 0`, and then each monomial `Xⱼ X_a^{d-1}` forces `dv j = 0`. -/
theorem veroneseDegDeriv_injective_of_ne_zero (n d : ℕ) (hd : 1 ≤ d) {v : Fin (n + 1) → 𝕜}
    (hv : v ≠ 0) : Function.Injective (veroneseDegDeriv n d v) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hw' : ∀ s, veroneseDegDeriv n d v w s = 0 := fun s => congrFun hw s
  have hd0 : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwa : w a = 0 := by
    have h := hw' (Sym.replicate d a)
    rw [veroneseDegDeriv_apply_replicate' n d hd a] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hd0 (pow_ne_zero _ ha))
  funext j
  by_cases hja : j = a
  · rw [hja, hwa]; rfl
  have h := hw' (veroneseDegElt n d hd a j)
  rw [veroneseDegDeriv_apply, Finset.sum_eq_single j] at h
  · rw [veroneseDegElt_val, Multiset.count_cons_self, Multiset.count_replicate,
      ite_eq_right (Ne.symm hja), Multiset.erase_cons_head, Multiset.map_replicate,
      Multiset.prod_replicate] at h
    simpa [pow_ne_zero _ ha] using h
  · intro k _ hk
    by_cases hka : k = a
    · rw [hka, hwa, mul_zero]
    · rw [veroneseDegElt_val, Multiset.count_cons, Multiset.count_replicate,
        ite_eq_right (Ne.symm hka), ite_eq_right hk]
      simp
  · simp

/-- At any nonzero point, the tangent space to the cone over `v_d(ℙⁿ)` has dimension `n+1`. -/
theorem finrank_veroneseTangent (n d : ℕ) (hd : 1 ≤ d) {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    Module.finrank 𝕜 (veroneseTangent n d v) = n + 1 := by
  rw [veroneseTangent, LinearMap.finrank_range_of_inj
    (veroneseDegDeriv_injective_of_ne_zero n d hd hv), Module.finrank_pi, Fintype.card_fin]

omit [CharZero 𝕜] in
theorem finrank_veroneseTangent_le (n d : ℕ) (v : Fin (n + 1) → 𝕜) :
    Module.finrank 𝕜 (veroneseTangent n d v) ≤ n + 1 :=
  (LinearMap.finrank_range_le _).trans (by simp)

/-! ### §E — Semicontinuity: from one configuration to general points

The combined tangent space at `r` points is the column space of the matrix
`veroneseTangentMatrix n d r`, whose entries `∂(Xˢ)/∂Xⱼ (pₖ)` are polynomials in the
coordinates of the points (`finrank_iSup_eq_rank_veroneseTangentMatrix`). By the semicontinuity
of rank (`TerraciniLemma.Semicontinuity`):

* a lower bound on the tangent span at one configuration holds at general points
  (`forGeneralPoints_le_finrank_iSup`), so **non-defectivity at one configuration of nonzero
  points implies non-defectivity at general points** (`forGeneralPoints_not_isDefective`);
* an upper bound at general points holds at every configuration
  (`finrank_iSup_le_of_forGeneralPoints`), so **defectivity at general points implies
  defectivity at every configuration of nonzero points** (`isDefective_of_forGeneralPoints`).
-/

omit [CharZero 𝕜] in
/-- The matrix of the combined derivative of the cone parametrization at `r` points, with the
coordinates `x (k, j)` of the points as indeterminates: the entry in row `s` and column
`(k, j)` is `∂(Xˢ)/∂Xⱼ` evaluated at the `k`-th point. -/
def veroneseTangentMatrix (n d r : ℕ) :
    Matrix (Sym (Fin (n + 1)) d) (Fin r × Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) 𝕜) :=
  fun s kj => rename (fun j => (kj.1, j)) (pderiv kj.2 (veroneseDegPoly n d s))

omit [CharZero 𝕜] in
/-- The span of the images of finitely many linear maps is the image of their sum on the product
of the sources. -/
theorem iSup_range_eq_range_sum {ι M N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] (f : ι → M →ₗ[𝕜] N) :
    (⨆ k, LinearMap.range (f k)) = LinearMap.range (∑ k, f k ∘ₗ LinearMap.proj k) := by
  refine le_antisymm (iSup_le fun k => ?_) ?_
  · rintro _ ⟨w, rfl⟩
    refine ⟨Pi.single k w, ?_⟩
    simp [Finset.sum_apply, Pi.single_apply, apply_ite (f _)]
  · rintro _ ⟨w, rfl⟩
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ⟨w k, rfl⟩

omit [CharZero 𝕜] in
/-- The combined tangent space at `p` is the column space of `veroneseTangentMatrix` at `p`. -/
theorem finrank_iSup_eq_rank_veroneseTangentMatrix {n d r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜) :
    Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _)
      = ((veroneseTangentMatrix n d r).map (eval fun kj => p kj.1 kj.2)).rank := by
  classical
  rw [show (⨆ k, veroneseTangent n d (p k)) = _ from
    iSup_range_eq_range_sum fun k => veroneseDegDeriv (𝕜 := 𝕜) n d (p k), Matrix.rank]
  -- `∑ₖ dv(pₖ) ∘ projₖ = M(p) ∘ uncurry`
  have hcomp : (∑ k, veroneseDegDeriv (𝕜 := 𝕜) n d (p k) ∘ₗ LinearMap.proj k)
      = ((veroneseTangentMatrix n d r).map (eval fun kj => p kj.1 kj.2)).mulVecLin ∘ₗ
        (LinearEquiv.curry 𝕜 𝕜 (Fin r) (Fin (n + 1))).symm.toLinearMap := by
    refine LinearMap.ext fun w => funext fun s => ?_
    simp [veroneseDegDeriv, polyDeriv_apply, Matrix.mulVec, dotProduct, veroneseTangentMatrix,
      eval_rename, Fintype.sum_prod_type, Function.comp_def, mul_comm, Finset.sum_apply]
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

omit [CharZero 𝕜] in
/-- **Lower bounds on the tangent span spread from one configuration to general points.** -/
theorem forGeneralPoints_le_finrank_iSup {n d r m : ℕ} (p₀ : Fin r → Fin (n + 1) → 𝕜)
    (h : m ≤ Module.finrank 𝕜 (⨆ k, (veroneseTangent n d (p₀ k)) : Submodule 𝕜 _)) :
    ForGeneralPoints r (n + 1) fun p =>
      m ≤ Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _) := by
  rw [forGeneralPoints_iff_holdsGenerically]
  rw [finrank_iSup_eq_rank_veroneseTangentMatrix] at h
  refine (HoldsGenerically.le_rank _ _ h).mono fun x hx => ?_
  rwa [finrank_iSup_eq_rank_veroneseTangentMatrix]

/-- **Upper bounds on the tangent span at general points hold at every configuration.** -/
theorem finrank_iSup_le_of_forGeneralPoints {n d r m : ℕ}
    (h : ForGeneralPoints r (n + 1) fun p =>
      Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _) ≤ m)
    (p : Fin r → Fin (n + 1) → 𝕜) :
    Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _) ≤ m := by
  have := CharZero.infinite 𝕜
  rw [forGeneralPoints_iff_holdsGenerically] at h
  rw [finrank_iSup_eq_rank_veroneseTangentMatrix]
  exact HoldsGenerically.rank_le _ (h.mono fun x hx => by
    rwa [finrank_iSup_eq_rank_veroneseTangentMatrix] at hx) _

/-- At `r` nonzero points the expected dimension is `min(binom(n+d,d), r(n+1))`. -/
theorem expectedDim_veroneseTangent {n d r : ℕ} (hd : 1 ≤ d) (p : Fin r → Fin (n + 1) → 𝕜)
    (hp : ∀ k, p k ≠ 0) :
    expectedDim (fun k => (veroneseTangent n d (p k)))
      = min ((n + d).choose d) (r * (n + 1)) := by
  unfold expectedDim
  rw [finrank_ambient_veroneseDeg, Finset.sum_congr rfl
    (fun k _ => finrank_veroneseTangent n d hd (hp k))]
  simp

omit [CharZero 𝕜] in
/-- The expected dimension never exceeds `min(binom(n+d,d), r(n+1))`. -/
theorem expectedDim_veroneseTangent_le {n d r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜) :
    expectedDim (fun k => (veroneseTangent n d (p k)))
      ≤ min ((n + d).choose d) (r * (n + 1)) := by
  have hk : ∀ k, Module.finrank 𝕜 (veroneseTangent n d (p k)) ≤ n + 1 := fun k =>
    finrank_veroneseTangent_le n d (p k)
  unfold expectedDim
  rw [finrank_ambient_veroneseDeg]
  refine min_le_min le_rfl ?_
  calc ∑ k, Module.finrank 𝕜 (veroneseTangent n d (p k))
      ≤ ∑ _k : Fin r, (n + 1) := Finset.sum_le_sum fun k _ => hk k
    _ = r * (n + 1) := by simp

/-- **Non-defectivity at one configuration of nonzero points implies non-defectivity at general
points.** -/
theorem forGeneralPoints_not_isDefective {n d r : ℕ} (hd : 1 ≤ d) (p₀ : Fin r → Fin (n + 1) → 𝕜)
    (hp₀ : ∀ k, p₀ k ≠ 0)
    (h : ¬ IsDefective (fun k => (veroneseTangent n d (p₀ k)))) :
    ForGeneralPoints (𝕜 := 𝕜) r (n + 1) fun p =>
      ¬ IsDefective (fun k => (veroneseTangent n d (p k))) := by
  unfold IsDefective at h
  rw [not_lt, expectedDim_veroneseTangent hd p₀ hp₀] at h
  refine (forGeneralPoints_le_finrank_iSup p₀ h).mono fun p hp => ?_
  unfold IsDefective
  exact not_lt.mpr ((expectedDim_veroneseTangent_le p).trans hp)

/-- **Defectivity at general points implies defectivity at every configuration of nonzero
points.** -/
theorem isDefective_of_forGeneralPoints {n d r : ℕ} (hd : 1 ≤ d)
    (h : ForGeneralPoints (𝕜 := 𝕜) r (n + 1) fun p =>
      IsDefective (fun k => (veroneseTangent n d (p k))))
    (p : Fin r → Fin (n + 1) → 𝕜) (hp : ∀ k, p k ≠ 0) :
    IsDefective (fun k => (veroneseTangent n d (p k))) := by
  have := CharZero.infinite 𝕜
  set E := min ((n + d).choose d) (r * (n + 1))
  -- at general points the span has dimension `< E`, i.e. `≤ E - 1`; hence everywhere
  have hgen : ForGeneralPoints r (n + 1) fun p =>
      Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _)
        ≤ E - 1 :=
    h.mono fun p hp => by
      have := expectedDim_veroneseTangent_le (𝕜 := 𝕜) (n := n) (d := d) p
      unfold IsDefective at hp
      beta_reduce at hp
      omega
  have hE : 0 < E := by
    obtain ⟨p', hp'⟩ := h.exists_point
    have := expectedDim_veroneseTangent_le (𝕜 := 𝕜) (n := n) (d := d) p'
    unfold IsDefective at hp'
    beta_reduce at hp'
    omega
  unfold IsDefective
  rw [expectedDim_veroneseTangent hd p hp]
  beta_reduce
  have := finrank_iSup_le_of_forGeneralPoints hgen p
  omega

/-- **A single point is never defective** (for `d ≥ 1`): one tangent space has the expected
dimension `n + 1 ≤ binom(n+d,d)`. -/
theorem not_isDefective_one {n d : ℕ} (hd : 1 ≤ d) (p : Fin 1 → Fin (n + 1) → 𝕜)
    (hp : ∀ k, p k ≠ 0) :
    ¬ IsDefective (fun k => (veroneseTangent n d (p k))) := by
  unfold IsDefective
  rw [expectedDim_veroneseTangent hd p hp, not_lt, iSup_unique,
    finrank_veroneseTangent n d hd (hp default)]
  omega

end VeroneseDegree
