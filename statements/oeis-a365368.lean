import Mathlib

/-!
# A365368: First integer > n reached under iteration of map x -> (5/3)*round(x) when started at n, or -1 if no such integer is ever reached.

Source: https://oeis.org/A365368
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A365368 (Chai Wah Wu, Sep 02 2023): Conjecture: an
integer will always be reached, i.e. a(n) > 0 for all n.

Conventions:
* The sequence has offset 1 (data 5, 5, 5, 20, 10245, 10, 20, 10245, 15, 130, 30, 20, ...).
* The iteration is x_0 = n, x_(k+1) = (5/3)*round(x_k) in `ℚ`, with `round` the Mathlib rounding
  (half-way cases do not occur: every x_k is an integer or an integer times 5/3, so its fractional
  part is 0, 1/3 or 2/3). The helper `orb n k` is x_k.
* `An integer will always be reached, i.e. a(n) > 0` says that some iterate x_k (k >= 1) is an
  integer greater than n. The range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a365368

/-- The k-th iterate of x -> (5/3)*round(x) started at n. -/
def orb (n : ℕ) : ℕ → ℚ
  | 0 => n
  | (k + 1) => (5 / 3 : ℚ) * round (orb n k)

/-- The conjecture recorded in A365368. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m := by
  sorry

end OMA.S_oeis_a365368
