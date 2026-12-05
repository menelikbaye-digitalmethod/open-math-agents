import Mathlib

namespace OMA.S_arxiv_2608_00222

open MvPolynomial

/-- The Jacobian matrix `(∂F_i / ∂x_j)` of a polynomial map `F = (F_0, …, F_{n-1})`. -/
noncomputable def jacobian {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => pderiv j (F i)

/-- The polynomial self-map `ℂⁿ → ℂⁿ`, `x ↦ (F_0(x), …, F_{n-1}(x))`. -/
noncomputable def toFun {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) :
    (Fin n → ℂ) → (Fin n → ℂ) :=
  fun x i => eval x (F i)

/-- Main result of Gao, Counterexamples to the Jacobian conjecture in dimensions greater than
two (arXiv:2608.00222): the Jacobian conjecture fails in every dimension `n ≥ 3`. For every
`n ≥ 3` there is a polynomial map `F : ℂⁿ → ℂⁿ` whose Jacobian determinant is a nonzero
constant, but which is not injective and hence has no polynomial inverse. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → ∃ F : Fin n → MvPolynomial (Fin n) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (jacobian F).det = C c) ∧
      ¬ Function.Injective (toFun F) ∧
      ¬ ∃ G : Fin n → MvPolynomial (Fin n) ℂ,
          ∀ x : Fin n → ℂ, toFun G (toFun F x) = x ∧ toFun F (toFun G x) = x := by
  sorry

end OMA.S_arxiv_2608_00222
