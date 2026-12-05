import Mathlib

namespace OMA.S_oeis_a306427

/-- The two factors within each pair are in increasing order.
The pair with the larger product is written first. -/
def consecutiveProducts (m : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {q | let (a, b, c, d) := q
       0 < a ∧ a < b ∧ 0 < c ∧ c < d ∧
       a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
       a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ d ∣ m ∧ a * b = c * d + 1}

def IsTerm (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsLeast {x : ℕ | 0 < x ∧ (consecutiveProducts x).ncard = n} m

/-- A306427 has an infinite subsequence whose multiples by any fixed
integer `q > 1` also form a subsequence. Since each count has at most
one least representative, the two increasing index sequences can be
chosen from any infinite set of such pairs.
Source: https://oeis.org/A306427 -/
theorem main :
    ∀ q : ℕ, 1 < q → Set.Infinite {m : ℕ | IsTerm m ∧ IsTerm (q * m)} := by
  sorry

end OMA.S_oeis_a306427
