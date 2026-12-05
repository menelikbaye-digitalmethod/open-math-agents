import Mathlib

/-!
# A214618: the Fermat–Catalan conjecture

Source: https://oeis.org/A214618
Credit: @jarrettbranch

A214618 lists the perfect powers `z^r` that can be written as `x^p + y^q`, where `x, y, z` are
positive coprime integers and `p, q, r` are positive integers with `1/p + 1/q + 1/r < 1`:
`9, 81, 512, 5041, 14884, 3805914951397, ...`. The entry records: *The Fermat-Catalan conjecture
states that there are only finitely many terms.*

Conventions:
* "Coprime" is pairwise coprimality of `x, y, z`. Given `x^p + y^q = z^r`, this is equivalent to
  `gcd(x, y) = 1`, so the reading does not matter.
* The terms are the values `z^r`, as in the data. `1/p + 1/q + 1/r < 1` is evaluated in `ℚ`.
* `main` states that the set of terms is finite.
-/

namespace OMA.S_oeis_a214618

/-- The terms of A214618: values `z^r = x^p + y^q` with `x, y, z` positive and pairwise coprime
and `p, q, r` positive with `1/p + 1/q + 1/r < 1`. -/
def terms : Set ℕ :=
  {m | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
    Nat.Coprime x y ∧ Nat.Coprime y z ∧ Nat.Coprime x z ∧
    (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧ x ^ p + y ^ q = z ^ r ∧ m = z ^ r}

/-- The Fermat–Catalan conjecture (OEIS A214618): there are only finitely many terms. -/
theorem main : terms.Finite := by
  sorry

end OMA.S_oeis_a214618
