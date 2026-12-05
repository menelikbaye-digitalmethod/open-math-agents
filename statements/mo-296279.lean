import Mathlib

/-!
# MathOverflow 296279

Source: https://mathoverflow.net/questions/296279

Let `k` be a field of characteristic zero, and assume the Jacobian conjecture
in all dimensions strictly less than `n`. If an endomorphism of `k[x₁,…,xₙ]`
has invertible Jacobian but is not an automorphism, must the intersection of
the images of its iterates equal the constant polynomials?

The two-dimensional case is a theorem of Shpilrain–Yu (and of Kraft over `ℂ`).
The lower-dimensional hypothesis is the standing assumption from the comments
on the source thread.
-/

open MvPolynomial

namespace OMA.S_mo_296279

/-- The Jacobian matrix of a `k`-algebra endomorphism of `k[x₁,…,xₙ]`, with
`(i,j)`-entry equal to the partial derivative of the image of `xⱼ` with
respect to `xᵢ`. -/
noncomputable def jacobianMatrix {k : Type} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) k) :=
  Matrix.of fun i j => pderiv i (f (X j))

def HasInvertibleJacobian {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) : Prop :=
  ∃ c : k, c ≠ 0 ∧ (jacobianMatrix f).det = C c

/-- The Jacobian conjecture in dimension `n` over `k`. -/
def JacobianConjecture (k : Type) [Field k] (n : ℕ) : Prop :=
  ∀ (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k),
    HasInvertibleJacobian f → Function.Bijective ⇑f

theorem main :
    ∀ (n : ℕ) (k : Type) [Field k] [CharZero k],
      (∀ m < n, JacobianConjecture k m) →
        ∀ (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k),
          HasInvertibleJacobian f →
          ¬ Function.Bijective ⇑f →
            (⋂ i : ℕ, Set.range ((⇑f)^[i])) =
              Set.range (C : k → MvPolynomial (Fin n) k) := by
  sorry

end OMA.S_mo_296279
