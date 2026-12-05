import Mathlib

/-!
# p-adic valuation of a product of cyclotomic values

Source: https://mathoverflow.net/questions/512630
Credit: @datdzrgb

The threshold for p may depend on n and q. For prime q, the cyclotomic value at k
is the sum of the powers of k with exponents from 0 through q - 1.
-/

namespace OMA.S_mo_512630

theorem main :
    ∀ n q : ℕ, 0 < n → q.Prime →
      ∃ P : ℕ, ∀ p ≥ P, p.Prime → q ∣ p - 1 →
        padicValNat p (∏ k ∈ Finset.Icc 1 (n * p), ∑ j ∈ Finset.range q, k ^ j) =
          n * (q - 1) := by
  sorry

end OMA.S_mo_512630
