import Mathlib

/-!
# Is there a simple proof that representations of GL(n,k) are determined by their restriction to diagonal matrices?

Source: https://mathoverflow.net/questions/466231 (John C. Baez, 1 March 2024)
Credit: @sobrien032

Question. “Find a "simple" proof that this functor is essentially injective
(https://ncatlab.org/nlab/show/essentially+injective+functor): i.e., if two representations of
$\mathrm{GL}(n,k)$ become isomorphic when restricted to $D(n,k)$, they had to be isomorphic in the
first place.”

`main` states essential injectivity of restriction for finite-dimensional algebraic
representations over every field of characteristic zero.

Conventions:
* A finite-dimensional vector space is written in a chosen basis as `Fin m → k`. The two
  representation dimensions are independent. All dimensions, including zero, are allowed.
* `Matrix.GeneralLinearGroup (Fin n) k` is the group of units in the matrix ring.
  `diagonalInclusion` parametrizes its invertible diagonal subgroup by `Fin n → kˣ`.
* `IsAlgebraic` expresses regularity over `k`. The coordinate ring of the principal open
  set GL(n) is the polynomial ring in the matrix entries with the determinant inverted.
  Clearing denominators by a common determinant power therefore describes exactly the
  regular matrix coefficients. In characteristic zero, the k-points of GL(n) and of
  GL(n) × GL(n) are Zariski dense, so a regular map multiplicative on k-points gives
  the corresponding morphism of algebraic groups. Its inverse determinant coordinate is
  regular because the inverse of its value is its value at the inverse input matrix.
* An isomorphism is a k-linear equivalence intertwining every element of the relevant group.
  The hypothesis and conclusion can use different linear equivalences.
* The preference for a simple proof is a request about method. The later formulation using
  characters is offered as a route to the same goal, so the statement gives the requested
  implication for restrictions.
-/

namespace OMA.S_mo_466231

/-- Finite-dimensional representations of the group of invertible matrices, in standard bases. -/
abbrev MatrixRepresentation (k : Type*) [Field k] (n m : ℕ) :=
  Representation k (Matrix.GeneralLinearGroup (Fin n) k) (Fin m → k)

/-- The inclusion of the split diagonal torus, parametrized by its diagonal entries. -/
def diagonalInclusion (k : Type*) [Field k] (n : ℕ) :
    (Fin n → kˣ) →* Matrix.GeneralLinearGroup (Fin n) k where
  toFun d :=
    { val := Matrix.diagonal fun i => (d i).val
      inv := Matrix.diagonal fun i => ((d i)⁻¹).val
      val_inv := by simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_one]
      inv_val := by simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_one] }
  map_one' := Units.ext (by simp [Matrix.diagonal_one])
  map_mul' d e := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

/-- Regularity of the matrix coefficients on the principal open set where the determinant is
nonzero. A common power of the determinant clears the denominators of the finitely many entries. -/
def IsAlgebraic {k : Type*} [Field k] {n m : ℕ} (ρ : MatrixRepresentation k n m) : Prop :=
  ∃ r : ℕ, ∀ i j : Fin m, ∃ P : MvPolynomial (Fin n × Fin n) k,
    ∀ g : Matrix.GeneralLinearGroup (Fin n) k,
      MvPolynomial.eval (fun a => g.val a.1 a.2) P =
        g.val.det ^ r * LinearMap.toMatrixAlgEquiv' (ρ g) i j

/-- Essential injectivity of restriction from the general linear group to its diagonal torus. -/
theorem main : ∀ (k : Type*) [Field k] [CharZero k] (n m l : ℕ)
    (ρ : MatrixRepresentation k n m) (σ : MatrixRepresentation k n l),
    IsAlgebraic ρ → IsAlgebraic σ →
    (∃ e : (Fin m → k) ≃ₗ[k] (Fin l → k),
      ∀ (d : Fin n → kˣ) (x : Fin m → k),
        e (ρ (diagonalInclusion k n d) x) = σ (diagonalInclusion k n d) (e x)) →
    ∃ e : (Fin m → k) ≃ₗ[k] (Fin l → k),
      ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (x : Fin m → k), e (ρ g x) = σ g (e x) := by
  sorry

end OMA.S_mo_466231
