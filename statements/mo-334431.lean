import Mathlib

/-!
# Fast coefficient formulas for arithmetic-progression roots

Source: https://mathoverflow.net/questions/334431

This treats the arithmetic-progression case. A product on twice
as many consecutive roots is a product of one smaller polynomial
with its translate. The factorial-scaled translation is one
coefficient convolution. Over a field with suitable fast
multiplication and invertible factorials, the doubling recurrence
therefore has the cost of a geometric sum of multiplication sizes.
-/

namespace OMA.S_mo_334431

open Polynomial

noncomputable def consecutive {R : Type} [CommRing R] (a d : R) (n : ℕ) : Polynomial R :=
  ∏ i ∈ Finset.range n, (X - C (a + (i : R) * d))

theorem main :
    (∀ (R : Type) [CommRing R] (a d : R) (n : ℕ),
      consecutive a d (2 * n) = consecutive a d n *
        (consecutive a d n).comp (X - C ((n : R) * d))) ∧
    (∀ (R : Type) [Field R] (p : Polynomial R) (c : R) (n : ℕ),
      p.natDegree ≤ n → (∀ l ≤ n, (l.factorial : R) ≠ 0) →
      ∀ k ≤ n, (k.factorial : R) * (p.comp (X + C c)).coeff k =
        ∑ l ∈ Finset.range (n - k + 1),
          ((k + l).factorial : R) * p.coeff (k + l) * c ^ l / (l.factorial : R)) := by
  sorry

end OMA.S_mo_334431
