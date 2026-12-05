import Mathlib

/-!
# A general form of mappings preserving angle between vectors and their image in R^8

Source: https://mathoverflow.net/questions/264269
Credit: @xor2k

The question (MathOverflow 264269) reads:
  In R^8, identified with the octonion algebra O, mappings f: O -> O of the form x -> xu and
  x -> ux, where u is a fixed unit octonion (i.e. ||u||=1), are orthogonal and preserving the
  angle between x and f(x) (i.e. <f(x),x>/||x||^2 = const_f for x in O).
  Is an arbitrary orthogonal mapping with this property of one of this form?

What is stated: `main` is the claim that the answer is yes: every orthogonal linear map f of
R^8 for which the ratio <f(x),x>/||x||^2 is the same number c for all nonzero x is a right
multiplication x -> xu or a left multiplication x -> ux by a unit octonion u. The first sentence
(that these multiplications are orthogonal and have the property) is a premise of the asker
and is not stated.

Where it is settled: the only answer on the page (score 2) says that the orthogonal maps with a
right angle between x and f(x) form a 12-dimensional manifold, while the left and the right
multiplications by imaginary unit octonions form two 6-spheres in it; the answer is therefore
no. The data dump of April 2024 was used; later answers and edits were not seen.

Conventions:
* R^8 is `Fin 8 → ℝ` with the standard inner product `x ⬝ᵥ y` (dot product); ||x||^2 is
  `x ⬝ᵥ x`, and a unit vector u has `u ⬝ᵥ u = 1`.
* An orthogonal mapping is an ℝ-linear map f with `f x ⬝ᵥ f y = x ⬝ᵥ y` for all x, y.
* The property: there is a real c with `f x ⬝ᵥ x = c * (x ⬝ᵥ x)` for all x (for x = 0 both
  sides vanish, so this is the ratio condition of the question for x ≠ 0).
* The identification of R^8 with the octonions: the coordinates x 0, ..., x 7 of x are those
  of the pair of quaternions (x 0 + x 1 i + x 2 j + x 3 k, x 4 + x 5 i + x 6 j + x 7 k), and
  pairs are multiplied by the Cayley-Dickson rule (a, b) (c, d) = (a c - conj(d) b, d a +
  b conj(c)), which gives the octonions with the standard Euclidean norm. Any other
  identification of R^8 with O under which the octonion norm is the Euclidean norm differs
  from this one by an orthogonal algebra isomorphism, and conjugating by it preserves both the
  class of maps of the hypothesis and the two forms of the conclusion, so the answer does not
  depend on this choice.
-/

namespace OMA.S_mo_264269

open Matrix

/-- The pair of quaternions with the coordinates of a vector of R^8. -/
def toPair (x : Fin 8 → ℝ) : Quaternion ℝ × Quaternion ℝ :=
  (⟨x 0, x 1, x 2, x 3⟩, ⟨x 4, x 5, x 6, x 7⟩)

/-- The vector of R^8 with the coordinates of a pair of quaternions. -/
def ofPair (p : Quaternion ℝ × Quaternion ℝ) : Fin 8 → ℝ :=
  ![p.1.re, p.1.imI, p.1.imJ, p.1.imK, p.2.re, p.2.imI, p.2.imJ, p.2.imK]

/-- The octonion product on R^8 (Cayley-Dickson doubling of the quaternions). -/
noncomputable def omul (x y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ofPair ((toPair x).1 * (toPair y).1 - star (toPair y).2 * (toPair x).2,
    (toPair y).2 * (toPair x).1 + (toPair x).2 * star (toPair y).1)

/-- Yes to the question: every orthogonal map of R^8 = O that preserves the angle between x and
f(x) is a right or a left multiplication by a unit octonion. -/
theorem main : ∀ f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ),
    (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) →
    (∃ c : ℝ, ∀ x, f x ⬝ᵥ x = c * (x ⬝ᵥ x)) →
    ∃ u : Fin 8 → ℝ, u ⬝ᵥ u = 1 ∧ ((∀ x, f x = omul x u) ∨ (∀ x, f x = omul u x)) := by
  sorry

end OMA.S_mo_264269
