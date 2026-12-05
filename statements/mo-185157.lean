import Mathlib

/-!
# Probability that a sum of independent random variables hits a point

Source: https://mathoverflow.net/questions/185157
Credit: @jaredwilder

READING CHOICES:
- The source asks for an upper bound on the maximal point mass of the sum.
- Its third answer asserts that the product of the individual maximal point
  masses, a lower bound, is also a general upper bound. We test that explicit
  proposed upper bound, which would be an exact answer if true.
- Each variable takes values in ℤ, a normed space embedded in ℝ, with a
  finitely supported probability law. A counterexample here disproves the
  general assertion about arbitrary normed spaces.
- The independent joint law is the product of individual finite laws.
- p_i is exactly the largest atom mass: the upper bound is attained at some
  value in the support. No strictly weaker interpretation of p_i is used.
-/

namespace OMA.S_mo_185157

noncomputable def atomMass {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (z : ℤ) : ℝ := by
  classical
  exact ∑ ω : Ω, if X ω = z then w ω else 0

noncomputable def sumMass {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (w : Fin n → Ω → ℝ) (X : Fin n → Ω → ℤ) (z : ℤ) : ℝ := by
  classical
  exact ∑ ω : Fin n → Ω, if (∑ i : Fin n, X i (ω i)) = z then
    ∏ i : Fin n, w i (ω i) else 0

def IsModal {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (p : ℝ) : Prop :=
  (∀ z : ℤ, atomMass w X z ≤ p) ∧ ∃ z : ℤ, atomMass w X z = p

/-- The product of modal probabilities, proposed as a general upper bound in
the third answer, bounds every atom of the sum. -/
theorem main :
    ∀ (n : ℕ) (Ω : Type) [Fintype Ω] [DecidableEq Ω]
      (w : Fin n → Ω → ℝ) (X : Fin n → Ω → ℤ)
      (p : Fin n → ℝ),
      (∀ i, (∀ ω, 0 ≤ w i ω) ∧ (∑ ω : Ω, w i ω) = 1) →
      (∀ i, IsModal (w i) (X i) (p i)) →
      ∀ z : ℤ, sumMass w X z ≤ ∏ i : Fin n, p i := by
  sorry

end OMA.S_mo_185157
