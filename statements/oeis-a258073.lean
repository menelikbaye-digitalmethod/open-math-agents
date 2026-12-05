import Mathlib

/-!
# OEIS A258073: a(n) = 1 + 78557*2^n

Source: https://oeis.org/A258073
Credit: @rexmhall09

OEIS: "78557 is the (conjectured) smallest Sierpiński number (A076336). This means that every
number in the current sequence is composite."

The open part of the comment is the minimality of 78557 among Sierpiński numbers; the claim
formalized here is the stated consequence that every term `1 + 78557 * 2^n` (offset 0) is
composite, i.e. not prime. (Every term exceeds 1, so "not prime" is the same as "composite".)
-/

namespace OMA.S_oeis_a258073

/-- A258073(n) = 1 + 78557 * 2^n, offset 0. -/
def a (n : ℕ) : ℕ := 1 + 78557 * 2 ^ n

/-- Every term of A258073 is composite. -/
theorem main : ∀ n : ℕ, ¬ (a n).Prime := by
  sorry

end OMA.S_oeis_a258073
