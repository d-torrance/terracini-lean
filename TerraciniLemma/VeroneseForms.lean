module

public import TerraciniLemma.VeroneseDegree
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Forms on the Veronese cone, and the singular-form bound

A linear functional `χ` on the ambient space `Sym (Fin (n+1)) d → 𝕜` of `v_d(ℙⁿ)` pulls back
along the cone parametrization `veroneseDeg n d` to a degree-`d` form `x ↦ χ (v_d(x))` on
`𝕜^{n+1}`; conversely every degree-`d` form arises this way (its coefficients are the values of
`χ` on the coordinate vectors). This is the dictionary behind all of the
Alexander–Hirschowitz exceptional cases (Brambilla–Ottaviani, *On the Alexander–Hirschowitz
theorem*, J. Pure Appl. Algebra **212** (2008)):

> *If a nonzero degree-`d` form `F` is singular at `p₁, …, p_r`, then the hyperplane `{F = 0}`
> of `ℙ^N` contains all the tangent spaces `T_{v_d(pₖ)} v_d(ℙⁿ)`, so their span has dimension
> at most `N`, one less than the ambient cone.*

In the cone model this reads: if `χ ∘ v_d` is the polynomial `P ≠ 0`, and every partial
derivative of `P` vanishes at each `pₖ`, then `χ ∘ dv_d(pₖ) = dP(pₖ) = 0`
(`dual_veroneseDegDeriv`), i.e. every tangent space lies in `ker χ`
(`finrank_iSup_veroneseTangent_le_of_singular`). Singularity is the formal vanishing of the
partial derivatives (`pderiv`), so this works over any field of characteristic zero.

The file also provides:

* `veroneseForms n d` — the degree-`d` forms, as the submodule of functions
  `𝕜^{n+1} → 𝕜` of the shape `χ ∘ v_d`, closed under products (`mul_mem_veroneseForms`) and
  containing all linear forms (`linearMap_mem_veroneseForms`);
* `veroneseFormOf_injective` — the Veronese variety is nondegenerate: a functional vanishing on
  the image of `v_d` is zero (equivalently, a nonzero form is a nonzero function);
* §D — double points: the forms singular at the points (`singularForms`) are the annihilator
  of the span of the tangent spaces, so
  `dim (T_{p₁} + ⋯ + T_{pᵣ}) + dim {forms singular at p₁, …, pᵣ} = binom(n+d,d)`
  (`finrank_iSup_veroneseTangent_add_finrank_singularForms`), and the tangent spaces at nonzero
  points are non-defective iff the double points impose independent conditions on forms of degree
  `d` (`not_isDefective_iff_finrank_singularForms`).
-/

@[expose] public section

noncomputable section VeroneseForms

open MvPolynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### §A — Forms as pullbacks of functionals -/

omit [CharZero 𝕜] in
/-- Pull a linear functional on the ambient space back along the cone parametrization `v_d`,
giving a degree-`d` form on `𝕜^{n+1}`. -/
def veroneseFormOf (n d : ℕ) :
    Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜) →ₗ[𝕜] ((Fin (n + 1) → 𝕜) → 𝕜) where
  toFun χ x := χ (veroneseDeg n d x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero 𝕜] in
@[simp]
theorem veroneseFormOf_apply (n d : ℕ) (χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜))
    (x : Fin (n + 1) → 𝕜) : veroneseFormOf n d χ x = χ (veroneseDeg n d x) := rfl

omit [CharZero 𝕜] in
/-- The degree-`d` forms on `𝕜^{n+1}`. -/
def veroneseForms (n d : ℕ) : Submodule 𝕜 ((Fin (n + 1) → 𝕜) → 𝕜) :=
  LinearMap.range (veroneseFormOf n d)

omit [CharZero 𝕜] in
/-- The Veronese coordinate at the concatenation of two multisets is the product of the
coordinates. -/
theorem veroneseDeg_append (n d₁ d₂ : ℕ) (x : Fin (n + 1) → 𝕜) (a : Sym (Fin (n + 1)) d₁)
    (b : Sym (Fin (n + 1)) d₂) :
    veroneseDeg n (d₁ + d₂) x (a.append b) = veroneseDeg n d₁ x a * veroneseDeg n d₂ x b := by
  simp [veroneseDeg, veroneseDegPoly, Sym.coe_append, Multiset.map_add, Multiset.prod_add]

omit [CharZero 𝕜] in
/-- A functional on `Sym (Fin (n+1)) d → 𝕜` is determined by its values on the coordinate
vectors. -/
theorem dual_apply_eq_sum (n d : ℕ) (χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜))
    (f : Sym (Fin (n + 1)) d → 𝕜) :
    χ f = ∑ s, f s * χ (Pi.single s 1) := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ χ f]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext t
  simp [Pi.single_apply, eq_comm]

omit [CharZero 𝕜] in
/-- **Forms multiply.** The product of a degree-`d₁` and a degree-`d₂` form is a form of
degree `d₁ + d₂`. -/
theorem mul_mem_veroneseForms {n d₁ d₂ d : ℕ} (hd : d₁ + d₂ = d)
    {f g : (Fin (n + 1) → 𝕜) → 𝕜} (hf : f ∈ veroneseForms n d₁) (hg : g ∈ veroneseForms n d₂) :
    f * g ∈ veroneseForms n d := by
  subst hd
  obtain ⟨χ₁, rfl⟩ := hf
  obtain ⟨χ₂, rfl⟩ := hg
  refine ⟨∑ a, ∑ b, (χ₁ (Pi.single a 1) * χ₂ (Pi.single b 1)) •
    LinearMap.proj (R := 𝕜) (φ := fun _ : Sym (Fin (n + 1)) (d₁ + d₂) => 𝕜) (a.append b), ?_⟩
  funext x
  rw [Pi.mul_apply, veroneseFormOf_apply, veroneseFormOf_apply, veroneseFormOf_apply,
    dual_apply_eq_sum n d₁ χ₁, dual_apply_eq_sum n d₂ χ₂, Finset.sum_mul_sum]
  simp only [LinearMap.coe_sum, LinearMap.coe_smul, LinearMap.coe_proj, Finset.sum_apply,
    Pi.smul_apply, Function.eval, veroneseDeg_append, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [CharZero 𝕜] in
/-- Every linear form is a form of degree `1`. -/
theorem linearMap_mem_veroneseForms (n : ℕ) (ℓ : Module.Dual 𝕜 (Fin (n + 1) → 𝕜)) :
    ⇑ℓ ∈ veroneseForms n 1 := by
  classical
  refine ⟨∑ i, ℓ (Pi.single i 1) •
    LinearMap.proj (R := 𝕜) (φ := fun _ : Sym (Fin (n + 1)) 1 => 𝕜) (Sym.replicate 1 i), ?_⟩
  funext x
  rw [veroneseFormOf_apply, LinearMap.pi_apply_eq_sum_univ ℓ x]
  simp only [LinearMap.coe_sum, LinearMap.coe_smul, LinearMap.coe_proj, Finset.sum_apply,
    Pi.smul_apply, Function.eval, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsingle : (fun j => if i = j then (1 : 𝕜) else 0) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, eq_comm]
  simp [veroneseDeg, veroneseDegPoly, Sym.replicate, hsingle, mul_comm]

/-! ### §B — Nondegeneracy: a nonzero form is a nonzero function -/

omit [CharZero 𝕜] in
private theorem prod_map_X_eq_monomial (n : ℕ) (m : Multiset (Fin (n + 1))) :
    (Multiset.map X m).prod = (monomial (Multiset.toFinsupp m) 1 : MvPolynomial (Fin (n + 1)) 𝕜) := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]

/-- **The Veronese variety is nondegenerate**: a functional vanishing on the whole image of
`v_d` is zero. Equivalently, `χ ↦ χ ∘ v_d` is injective, so a nonzero form is a nonzero
function. -/
theorem veroneseFormOf_injective (n d : ℕ) :
    Function.Injective (veroneseFormOf (𝕜 := 𝕜) n d) := by
  classical
  have := CharZero.infinite 𝕜
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro χ hχ
  -- The form `χ ∘ v_d` is evaluation of the polynomial `P = ∑ₛ χ(eₛ) Xˢ`.
  set P : MvPolynomial (Fin (n + 1)) 𝕜 :=
    ∑ s : Sym (Fin (n + 1)) d, monomial (Multiset.toFinsupp s.val) (χ (Pi.single s 1))
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro x
    have hx := congrFun hχ x
    simp only [veroneseFormOf_apply, Pi.zero_apply] at hx
    rw [dual_apply_eq_sum] at hx
    rw [map_zero, ← hx, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [veroneseDeg, veroneseDegPoly, prod_map_X_eq_monomial, eval_monomial, eval_monomial,
      one_mul, mul_comm]
  -- So every coefficient `χ(eₛ)` vanishes.
  have hcoeff : ∀ s : Sym (Fin (n + 1)) d, χ (Pi.single s 1) = 0 := by
    intro s
    have h := congrArg (fun Q : MvPolynomial (Fin (n + 1)) 𝕜 =>
      Q.coeff (Multiset.toFinsupp s.val)) hP
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h
    rwa [Finset.sum_eq_single s (fun t _ hts => ite_eq_right fun h' =>
      hts (Subtype.ext (Multiset.toFinsupp.injective h'))) (by simp), ite_eq_left rfl] at h
  refine LinearMap.ext fun f => ?_
  rw [dual_apply_eq_sum]
  simp [hcoeff]

/-- A nonzero functional is nonzero somewhere on the Veronese cone. -/
theorem exists_apply_veroneseDeg_ne_zero {n d : ℕ} {χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)}
    (hχ : χ ≠ 0) : ∃ x, χ (veroneseDeg n d x) ≠ 0 := by
  by_contra! h
  exact hχ (veroneseFormOf_injective n d (funext h))

/-! ### §C — The singular-form bound -/

omit [CharZero 𝕜] in
/-- The polynomial of the form `χ ∘ v_d`: `∑ₛ χ(eₛ) Xˢ`. -/
def formPoly {n d : ℕ} (χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)) :
    MvPolynomial (Fin (n + 1)) 𝕜 :=
  ∑ s, C (χ (Pi.single s 1)) * veroneseDegPoly n d s

omit [CharZero 𝕜] in
theorem eval_formPoly {n d : ℕ} (χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜))
    (x : Fin (n + 1) → 𝕜) : eval x (formPoly χ) = χ (veroneseDeg n d x) := by
  rw [dual_apply_eq_sum, formPoly, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, eval_C, veroneseDeg, mul_comm]

omit [CharZero 𝕜] in
/-- **The chain rule for forms.** A functional `χ` applied to a tangent vector of the cone is the
differential of the form `χ ∘ v_d`. -/
theorem dual_veroneseDegDeriv {n d : ℕ} (χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜))
    (p w : Fin (n + 1) → 𝕜) :
    χ (veroneseDegDeriv n d p w) = polyDeriv (formPoly χ) p w := by
  rw [dual_apply_eq_sum, polyDeriv_apply]
  simp only [veroneseDegDeriv, LinearMap.pi_apply, polyDeriv_apply, formPoly, map_sum,
    Derivation.leibniz, pderiv_C, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [mul_zero, add_zero, map_mul, eval_C]
    ring

/-- A form is determined by its values: if `χ ∘ v_d` is evaluation of `P`, then `P` is the
polynomial of `χ`. -/
theorem formPoly_eq {n d : ℕ} {χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)}
    {P : MvPolynomial (Fin (n + 1)) 𝕜} (hP : ∀ x, χ (veroneseDeg n d x) = eval x P) :
    formPoly χ = P := by
  have := CharZero.infinite 𝕜
  exact MvPolynomial.funext fun x => by rw [eval_formPoly, hP]

omit [CharZero 𝕜] in
/-- If every partial derivative of the polynomial of `χ` vanishes at `p`, then `χ` kills the
tangent space to the cone at `v_d(p)`. -/
theorem veroneseTangent_le_ker_of_singular {n d : ℕ}
    (χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)) {p : Fin (n + 1) → 𝕜}
    (hsing : ∀ j, eval p (pderiv j (formPoly χ)) = 0) :
    veroneseTangent n d p ≤ LinearMap.ker χ := by
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker, dual_veroneseDegDeriv, polyDeriv_eq_zero hsing, LinearMap.zero_apply]

omit [CharZero 𝕜] in
/-- A nonzero functional on the ambient space has kernel of dimension `binom(n+d,d) - 1`. -/
theorem finrank_ker_dual_veroneseDeg {n d : ℕ} {χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)}
    (hχ : χ ≠ 0) : Module.finrank 𝕜 (LinearMap.ker χ) = (n + d).choose d - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker χ
  rw [Module.Dual.range_eq_top_of_ne_zero hχ, finrank_top, Module.finrank_self,
    finrank_ambient_veroneseDeg] at h
  omega

/-- **The singular-form bound** (Brambilla–Ottaviani). Let `P ≠ 0` be a form of degree `d`
(`χ ∘ v_d` is evaluation of `P` for a functional `χ`) all of whose partial derivatives vanish at
every point `p k`. Then the tangent spaces to the cone over `v_d(ℙⁿ)` at the `v_d(p k)` span a
subspace of dimension at most `binom(n+d,d) - 1`: they all lie in the hyperplane `ker χ`. -/
theorem finrank_iSup_veroneseTangent_le_of_singular {n d r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜)
    {χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)} {P : MvPolynomial (Fin (n + 1)) 𝕜}
    (hP : ∀ x, χ (veroneseDeg n d x) = eval x P) (hP0 : P ≠ 0)
    (hsing : ∀ k j, eval (p k) (pderiv j P) = 0) :
    Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _) ≤ (n + d).choose d - 1 := by
  have hχP := formPoly_eq hP
  have hχ : χ ≠ 0 := by
    rintro rfl
    exact hP0 (by rw [← hχP, formPoly]; simp)
  rw [← finrank_ker_dual_veroneseDeg hχ]
  exact Submodule.finrank_mono
    (iSup_le fun k => veroneseTangent_le_ker_of_singular χ (by rw [hχP]; exact hsing k))

/-- **Defectivity from a dimension drop.** If the points are nonzero (so each tangent space has
the full dimension `n+1`) and the configuration is superabundant (`binom(n+d,d) ≤ r(n+1)`, so the
expected dimension is the whole ambient cone), then any bound `≤ binom(n+d,d) - 1` on the span of
the tangent spaces makes them defective. -/
theorem isDefective_of_finrank_le {n d r : ℕ} (hd : 1 ≤ d) (p : Fin r → Fin (n + 1) → 𝕜)
    (hp : ∀ k, p k ≠ 0) (hN : (n + d).choose d ≤ r * (n + 1))
    (hle : Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _) ≤ (n + d).choose d - 1) :
    IsDefective (fun k => veroneseTangent n d (p k)) := by
  have hpos : 0 < (n + d).choose d := Nat.choose_pos (by omega)
  unfold IsDefective
  rw [expectedDim_veroneseTangent hd p hp]
  beta_reduce
  omega

/-- **Defectivity from a singular form**: combine `finrank_iSup_veroneseTangent_le_of_singular`
with `isDefective_of_finrank_le`. -/
theorem isDefective_of_singular {n d r : ℕ} (hd : 1 ≤ d) (p : Fin r → Fin (n + 1) → 𝕜)
    (hp : ∀ k, p k ≠ 0) (hN : (n + d).choose d ≤ r * (n + 1))
    {χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)} {P : MvPolynomial (Fin (n + 1)) 𝕜}
    (hP : ∀ x, χ (veroneseDeg n d x) = eval x P) (hP0 : P ≠ 0)
    (hsing : ∀ k j, eval (p k) (pderiv j P) = 0) :
    IsDefective (fun k => veroneseTangent n d (p k)) :=
  isDefective_of_finrank_le hd p hp hN (finrank_iSup_veroneseTangent_le_of_singular p hP hP0 hsing)

/-! ### §D — Double points

A form of degree `d` vanishes doubly at `p` (is singular at `p`) when all its partial derivatives
vanish at `p`. By the chain rule for forms (`dual_veroneseDegDeriv`), these are exactly the
functionals killing the tangent space at `v_d(p)`. -/

omit [CharZero 𝕜] in
/-- `∂(formPoly χ)/∂xⱼ (x) = χ(dv_d(x)(eⱼ))`. -/
theorem eval_pderiv_formPoly {n d : ℕ} (χ : Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜))
    (x : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) :
    eval x (pderiv j (formPoly χ)) = χ (veroneseDegDeriv n d x (Pi.single j 1)) := by
  classical
  rw [dual_veroneseDegDeriv, polyDeriv_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
    (by simp), Pi.single_eq_same, mul_one]

omit [CharZero 𝕜] in
/-- The forms of degree `d` singular at every point `p k`: the forms through the double points
`2p₁, …, 2pᵣ`, as functionals `χ` with polynomial `formPoly χ`. -/
def singularForms (n d : ℕ) {r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜) :
    Submodule 𝕜 (Module.Dual 𝕜 (Sym (Fin (n + 1)) d → 𝕜)) where
  carrier := {χ | ∀ k j, eval (p k) (pderiv j (formPoly χ)) = 0}
  add_mem' {χ ψ} hχ hψ k j := by
    simp only [Set.mem_ofPred_eq, eval_pderiv_formPoly, LinearMap.add_apply] at *
    rw [hχ k j, hψ k j, add_zero]
  zero_mem' k j := by simp [eval_pderiv_formPoly]
  smul_mem' c χ hχ k j := by
    simp only [Set.mem_ofPred_eq, eval_pderiv_formPoly, LinearMap.smul_apply, smul_eq_mul] at *
    rw [hχ k j, mul_zero]

omit [CharZero 𝕜] in
/-- **The forms singular at the points are the annihilator of the tangent spaces.** -/
theorem singularForms_eq_dualAnnihilator {n d r : ℕ} (p : Fin r → Fin (n + 1) → 𝕜) :
    singularForms n d p = (⨆ k, veroneseTangent n d (p k)).dualAnnihilator := by
  classical
  ext χ
  have hle : ∀ k, (∀ j, eval (p k) (pderiv j (formPoly χ)) = 0) ↔
      veroneseTangent n d (p k) ≤ LinearMap.ker χ := fun k => by
    simp only [eval_pderiv_formPoly]
    rw [veroneseTangent, LinearMap.range_le_ker_iff]
    constructor
    · intro h
      refine LinearMap.pi_ext fun j c => ?_
      rw [show (Pi.single j c : Fin (n + 1) → 𝕜) = c • Pi.single j 1 by
          funext i; by_cases h : i = j <;> simp [h], map_smul,
        LinearMap.comp_apply, map_smul, h j]
      simp
    · intro h j
      exact LinearMap.congr_fun h (Pi.single j 1)
  rw [Submodule.mem_dualAnnihilator]
  show (∀ k j, _) ↔ _
  simp only [hle]
  rw [← iSup_le_iff]
  exact ⟨fun h w hw => h hw, fun h w hw => h w hw⟩

omit [CharZero 𝕜] in
/-- **Tangent spaces and double points.** The span of the tangent spaces at the `v_d(p k)` and
the space of forms of degree `d` singular at all the `p k` have complementary dimensions. -/
theorem finrank_iSup_veroneseTangent_add_finrank_singularForms {n d r : ℕ}
    (p : Fin r → Fin (n + 1) → 𝕜) :
    Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _)
      + Module.finrank 𝕜 (singularForms n d p) = (n + d).choose d := by
  rw [singularForms_eq_dualAnnihilator, Subspace.finrank_add_finrank_dualAnnihilator_eq,
    finrank_ambient_veroneseDeg]

/-- **Non-defectivity is interpolation.** At nonzero points, the tangent spaces to the cone over
`v_d(ℙⁿ)` are non-defective if and only if the double points impose independent conditions on
forms of degree `d`: the forms singular at all of them have the expected dimension
`max(binom(n+d,d) - r(n+1), 0)` (truncated subtraction). -/
theorem not_isDefective_iff_finrank_singularForms {n d r : ℕ} (hd : 1 ≤ d)
    (p : Fin r → Fin (n + 1) → 𝕜) (hp : ∀ k, p k ≠ 0) :
    ¬ IsDefective (fun k => veroneseTangent n d (p k)) ↔
      Module.finrank 𝕜 (singularForms n d p) = (n + d).choose d - r * (n + 1) := by
  have h := finrank_iSup_veroneseTangent_add_finrank_singularForms (𝕜 := 𝕜) (d := d) p
  have hle := finrank_iSup_le_expectedDim (fun k => veroneseTangent (𝕜 := 𝕜) n d (p k))
  unfold IsDefective
  rw [expectedDim_veroneseTangent hd p hp] at hle ⊢
  generalize Module.finrank 𝕜 (⨆ k, veroneseTangent n d (p k) : Submodule 𝕜 _) = T at h hle ⊢
  generalize r * (n + 1) = M at hle ⊢
  omega

end VeroneseForms
