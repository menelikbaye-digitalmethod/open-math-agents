import Mathlib

/-!
# Is n^6 + 6^n composite for all n > 1?

Source: https://mathoverflow.net/questions/490792
Credit: @jarrettbranch

The question (title): *Is n^6+6^n composite for all n>1?* The body asks whether one can prove that
there is no prime of this Leyland form for odd `n > 1`, noting that the case `n^4 + 4^n` is easy by
completing the square. (For even `n` both terms are even, so the number is even and composite.)

Conventions:
* `main` states the affirmative answer to the title question: `n^6 + 6^n` is not prime for every
  `n > 1` (it is then at least `100`, so "composite" is "not prime").
-/

namespace OMA.S_mo_490792

/-- The question of mo-490792, in the affirmative: `n^6 + 6^n` is composite for every `n > 1`. -/
theorem main : ∀ n : ℕ, 1 < n → ¬ (n ^ 6 + 6 ^ n).Prime := by
  sorry

end OMA.S_mo_490792
