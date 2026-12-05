import Mathlib

/-!
# Is every commutative real division algebra a field?

Source: https://mathoverflow.net/questions/105478
-- Credit: @max-otc

Will Sawin's comment on the question asserts: "A commutative division algebra is also
known as a field." So a finite-dimensional real division algebra with commutative
multiplication would have to be a field, that is, associative and unital. Adam Epstein's reply
points to nonassociative commutative division algebras, such as the 2-dimensional examples
in Althoen-Kugler, "When is R^2 a division algebra?". This refutes the claim.

The statement below is that refuted claim, exactly as made. A finite-dimensional real
algebra is a real vector space `Fin n → ℝ` with an `ℝ`-bilinear multiplication `m`, not assumed
associative or unital. It is a division algebra when it has no zero divisors, which in finite
dimension is equivalent to every equation `a * x = b` and `x * a = b` with `a ≠ 0` being
solvable. If `m` is commutative and a division algebra, then `m` is associative and has a
two-sided identity, so the algebra is a field.
-/

namespace OMA.S_mo_105478

theorem main : ∀ (n : ℕ) (m : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
    (∀ x y, m x y = m y x) →
    (∀ x y, m x y = 0 → x = 0 ∨ y = 0) →
    (∀ x y z, m (m x y) z = m x (m y z)) ∧ (∃ e, ∀ x, m e x = x ∧ m x e = x) := by
  sorry

end OMA.S_mo_105478
