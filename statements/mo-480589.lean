import Mathlib

/-!
# Numbers of positive terms in polynomials equal A069999

Source: https://mathoverflow.net/questions/480589
Credit: @marcusbuffett

The OEIS description of A069999 counts the distinct sums of squares of
the parts of a partition of n. Positive lists give the same set of values
because the order of the parts does not change either sum.
-/

namespace OMA.S_mo_480589

/-- `triangle k n` is the source's `P(n,k)`. -/
noncomputable def triangle : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | k + 1, n =>
    if n < k + 1 then 0
    else Polynomial.X ^ (n - k) * triangle k n + triangle k k

def squareSums (n : ℕ) : Set ℕ :=
  {b | ∃ parts : List ℕ, parts.sum = n ∧ (∀ a ∈ parts, 0 < a) ∧
    b = (parts.map fun a => a ^ 2).sum}

theorem main : ∀ n : ℕ, (triangle n n).support.card = (squareSums (n + 1)).ncard := by
  sorry

end OMA.S_mo_480589
