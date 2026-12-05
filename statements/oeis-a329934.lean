import Mathlib

namespace OMA.S_oeis_a329934

def nextValue (xs : List ℕ) : ℕ :=
  xs.count (xs.headD 0) + xs.count (xs[1]?.getD 0)

/-- After `n` extensions, the latest entry comes first in the stored list. -/
def reverseTerms : ℕ → List ℕ
  | 0 => [1, 1]
  | n + 1 => nextValue (reverseTerms n) :: reverseTerms n

def term (n : ℕ) : ℕ := (reverseTerms (n - 2)).headD 1

theorem main :
    ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n → term n ≤ C * Nat.log 2 n := by
  sorry

end OMA.S_oeis_a329934
