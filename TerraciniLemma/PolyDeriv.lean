module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Pi

/-!
# The differential of a polynomial, algebraically

For a polynomial `P` in the variables `σ` (finite) over a commutative ring `R`, its differential
at a point `x : σ → R` is the linear map `w ↦ ∑ᵢ (∂P/∂xᵢ)(x) wᵢ` (`polyDeriv P x`). No topology
is involved: the partial derivatives are Mathlib's formal `pderiv`.

Over a normed field this is the Fréchet derivative of `y ↦ P(y)`
(`TerraciniLemma.PolynomialCalculus`, `mvPolynomialDeriv`), but the Alexander–Hirschowitz
theorem only needs the algebraic version, and so holds over every field of characteristic zero.

The chain rule for a linear change of variables (`polyDeriv_bind₁_linear`, and its form for
polynomial functions, `polyDeriv_linearMap`) replaces the uniqueness of Fréchet derivatives in
the arguments that compare tangent spaces along linear maps.
-/

@[expose] public section

noncomputable section

open MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]

/-- The differential of `P` at `x`: `w ↦ ∑ᵢ (∂P/∂xᵢ)(x) wᵢ`. -/
def polyDeriv (P : MvPolynomial σ R) (x : σ → R) : (σ → R) →ₗ[R] R :=
  ∑ i, eval x (pderiv i P) • LinearMap.proj i

theorem polyDeriv_apply (P : MvPolynomial σ R) (x w : σ → R) :
    polyDeriv P x w = ∑ i, eval x (pderiv i P) * w i := by
  simp [polyDeriv]

/-- A polynomial whose partial derivatives all vanish at `x` has zero differential there. -/
theorem polyDeriv_eq_zero {P : MvPolynomial σ R} {x : σ → R}
    (h : ∀ i, eval x (pderiv i P) = 0) : polyDeriv P x = 0 :=
  LinearMap.ext fun w => by simp [polyDeriv_apply, h]

/-- Evaluating `P` in the coordinates `y = A x`. -/
theorem eval_bind₁_linear {τ : Type*} (A : τ → σ → R) (P : MvPolynomial τ R) (x : σ → R) :
    eval x (bind₁ (fun i => ∑ k, C (A i k) * X k) P) = eval (fun i => ∑ k, A i k * x k) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **The chain rule for a linear change of variables.** If `Q` is `P` in the coordinates
`y = A x` (`Q = P(∑ⱼ A₀ⱼ xⱼ, …)`), then `∂Q/∂xⱼ (x) = ∑ᵢ (∂P/∂yᵢ)(A x) Aᵢⱼ`. -/
theorem eval_pderiv_bind₁_linear {τ : Type*} [Fintype τ] (A : τ → σ → R) (P : MvPolynomial τ R)
    (x : σ → R) (j : σ) :
    eval x (pderiv j (bind₁ (fun i => ∑ k, C (A i k) * X k) P)) =
      ∑ i, eval (fun i => ∑ k, A i k * x k) (pderiv i P) * A i j := by
  classical
  have hX : ∀ i, eval x (pderiv j (∑ k, C (A i k) * X k : MvPolynomial σ R)) = A i j := by
    intro i
    simp [pderiv_X, Pi.single_apply]
  have hev := eval_bind₁_linear A (x := x)
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, bind₁_X_right, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul,
      map_mul, hp, hX, hev]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, Pi.single_apply,
      apply_ite (eval _), eval_X, map_zero, mul_ite, mul_one, mul_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.mul_sum, map_sum, eval_C]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

/-- **The chain rule for a linear change of variables**, for the differential:
`d(P ∘ A)(x) w = dP(A x)(A w)`. -/
theorem polyDeriv_bind₁_linear {τ : Type*} [Fintype τ] (A : τ → σ → R) (P : MvPolynomial τ R)
    (x w : σ → R) :
    polyDeriv (bind₁ (fun i => ∑ k, C (A i k) * X k) P) x w =
      polyDeriv P (fun i => ∑ k, A i k * x k) (fun i => ∑ k, A i k * w k) := by
  simp only [polyDeriv_apply, eval_pderiv_bind₁_linear, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A linear map in coordinates: `(L x)ᵢ = ∑ₖ (L eₖ)ᵢ xₖ`. -/
theorem linearMap_apply_eq_sum {τ : Type*} [DecidableEq σ] (L : (σ → R) →ₗ[R] (τ → R))
    (x : σ → R) : L x = fun i => ∑ k, L (Pi.single k 1) i * x k := by
  funext i
  rw [LinearMap.pi_apply_eq_sum_univ L x, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (fun j => if k = j then (1 : R) else 0) = Pi.single k 1 := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, hk]

/-- **The chain rule for polynomial functions along a linear map.** If `P ∘ L` and `Q` are the
same function, then `dP(L y)(L w) = dQ(y)(w)`. (Over an infinite domain, a polynomial is
determined by its values.) -/
theorem polyDeriv_linearMap [IsDomain R] [Infinite R] {τ : Type*} [Fintype τ]
    (L : (σ → R) →ₗ[R] (τ → R)) {P : MvPolynomial τ R} {Q : MvPolynomial σ R}
    (h : ∀ y, eval (L y) P = eval y Q) (y w : σ → R) :
    polyDeriv P (L y) (L w) = polyDeriv Q y w := by
  classical
  set A : τ → σ → R := fun i k => L (Pi.single k 1) i
  have hQ : Q = bind₁ (fun i => ∑ k, C (A i k) * X k) P :=
    MvPolynomial.funext fun y => by rw [eval_bind₁_linear, ← h, linearMap_apply_eq_sum L y]
  rw [hQ, polyDeriv_bind₁_linear, ← linearMap_apply_eq_sum, ← linearMap_apply_eq_sum]
