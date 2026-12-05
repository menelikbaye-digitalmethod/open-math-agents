import Mathlib

namespace OMA.S_oeis_a359664

/-- A legal move in the prime maze changes one binary digit. Flipping a
leading zero to one also accounts for the allowed addition of a leading one. -/
def Move (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ ∃ i : ℕ, p ^^^ (2 ^ i) = q

/-- The conjectured separation of rooms 2 and 11 in the prime maze of
A059459 and A359664. -/
theorem main : ¬ Relation.ReflTransGen Move 2 11 := by
  sorry

end OMA.S_oeis_a359664
