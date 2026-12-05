import FormalConjectures.OEIS.«77408»

/-!
# OeisA77408.conjecture: split off the first 41 terms

H1 is the conjecture for `n ≤ 40`: none of the first 41 terms of the base-3 Reverse and Add
trajectory of 103 is a base-3 palindrome (a finite computation). H2 is the open part `n > 40`.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA77408_conjecture_R1

/-- The first terms, `n ≤ 40`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 40 → ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n)

/-- The open part, `n > 40`. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n)

theorem main : H1 → H2 → type_of% @OeisA77408.conjecture := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 40 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_OeisA77408_conjecture_R1
