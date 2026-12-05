import Mathlib

/-!
# Almost blocking sets in F_q^2

Source: https://mathoverflow.net/questions/288505
Credit: @zarnab222-dev

This states the vanishing lemma the source uses in its proof that a blocking set of the affine
plane over F_q has at least 2q - 1 points: for every monomial x^m y^n with min(m, n) < q - 1,
the sum of x^m y^n over all (x, y) in F_q^2 is 0. Stated here for every finite field K with
q = card K elements and natural numbers m, n with min m n < q - 1, using the Lean convention
0^0 = 1, which is the one the polynomial argument needs. The source writes p - 1 for q - 1
at this point, an evident slip.
-/

namespace OMA.S_mo_288505

theorem main : ∀ (K : Type) [Field K] [Fintype K] (m n : ℕ),
    min m n < Fintype.card K - 1 →
    ∑ x : K, ∑ y : K, x ^ m * y ^ n = 0 := by
  sorry

end OMA.S_mo_288505
