import Mathlib

/-!
# Polynomial maps of complex affine space with nowhere vanishing Jacobian are Zariski open

Source: https://mathoverflow.net/questions/314055

Question 1 of the source: let `n` be a positive integer and `F : ℂ^n → ℂ^n` a polynomial
mapping such that the determinant of the Jacobian `det (J(F))` never vanishes. Is it true that
`F(U)` is Zariski open for any Zariski open set `U`?

We formalize Question 1, the only part of the post that is a single precise claim (Questions 2
and 3 ask whether a similar result holds for varieties and schemes, and what happens there).
The question is stated as the affirmative claim.

Conventions.
* Points of `ℂ^n` are functions `Fin n → ℂ`; `n` is a natural number with `0 < n`.
* A polynomial mapping is a tuple `F : Fin n → MvPolynomial (Fin n) ℂ` of `n` polynomials in `n`
  variables; the map on points is `polyMap F x = fun i => MvPolynomial.eval x (F i)`.
* The Jacobian matrix `jacobian F` has entry `(i, j)` equal to the formal partial derivative
  `MvPolynomial.pderiv j (F i)`; the hypothesis says that its determinant, evaluated at any point
  `x` of `ℂ^n`, is nonzero.
* A subset `U` of `ℂ^n` is Zariski open (`IsZariskiOpen U`) when its complement is the common zero
  set of some set `S` of polynomials (the classical Zariski topology on the set of closed points;
  `S` may be empty or infinite, so `Set.univ` and `∅` are Zariski open).
-/

namespace OMA.S_mo_314055

/-- A subset of `ℂ^n` is Zariski open when its complement is the common zero locus of a set of
polynomials. -/
def IsZariskiOpen {n : ℕ} (U : Set (Fin n → ℂ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ), Uᶜ = {x | ∀ p ∈ S, MvPolynomial.eval x p = 0}

/-- The map `ℂ^n → ℂ^n` on points defined by a tuple of polynomials. -/
noncomputable def polyMap {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.eval x (F i)

/-- The Jacobian matrix of a polynomial mapping: entry `(i, j)` is `∂ F_i / ∂ x_j`. -/
noncomputable def jacobian {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => MvPolynomial.pderiv j (F i)

theorem main : ∀ n : ℕ, 0 < n → ∀ F : Fin n → MvPolynomial (Fin n) ℂ,
    (∀ x : Fin n → ℂ, MvPolynomial.eval x (jacobian F).det ≠ 0) →
    ∀ U : Set (Fin n → ℂ), IsZariskiOpen U → IsZariskiOpen (polyMap F '' U) := by
  sorry

end OMA.S_mo_314055
