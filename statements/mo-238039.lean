import Mathlib

namespace OMA.S_mo_238039

/-- The part multiplicities of a partition of `n` into `k` positive
parts are indexed by part size `i + 1`, with every multiplicity at
most `k`. Each partition contributes the product of its part factorials. -/
def partitionWeight (n k : ℕ) : ℕ :=
  ∑ m : Fin n → Fin (k + 1),
    if (∑ i, (i.val + 1) * (m i).val) = n ∧ (∑ i, (m i).val) = k then
      ∏ i, (i.val + 1).factorial ^ (m i).val
    else 0

/-- The weighted partition sum is the coefficient of `x^n y^k` in
the product of geometric factors `∑_j (i! x^i y)^j`. For this
coefficient, retain part sizes through `n` and powers through `k`.
The outer polynomial variable is `y`, the inner variable `x`. -/
theorem main : ∀ n k : ℕ,
    let G : Polynomial (Polynomial ℕ) :=
      ∏ i : Fin n, ∑ j : Fin (k + 1), Polynomial.monomial j.val
        (Polynomial.monomial ((i.val + 1) * j.val) ((i.val + 1).factorial ^ j.val))
    (G.coeff k).coeff n = partitionWeight n k := by
  sorry

end OMA.S_mo_238039
