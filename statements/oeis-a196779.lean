import Mathlib

/-!
# OEIS A196779: finiteness of a(n) for n > 4

Source: https://oeis.org/A196779
Credit: @max-otc

Claim: for every n > 4, a(n) is finite. Here a(n) is the least m > 1 such that none of the numbers
n^m + s1 * n^k + s2 (s1, s2 ∈ {1, -1}, 0 ≤ k < m) is prime.
The comment writes 'a>4'; I read it as 'n>4'.
Conventions: computations are in ℤ, and the sign choices are independent. For k = 0 this includes
the values n^m, n^m ± 2. Finiteness of a(n) is stated as the existence of a suitable m > 1.
Not stated here: the remarks about a(2), a(3), a(4) being conjecturally infinite.
-/

namespace OMA.S_oeis_a196779

/-- `Good n m`: m > 1 and no prime of the form n^m ± n^k ± 1 for any 0 ≤ k < m. -/
def Good (n m : ℕ) : Prop :=
  1 < m ∧ ∀ k : ℕ, k < m → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    ¬ Prime ((n : ℤ) ^ m + s * (n : ℤ) ^ k + t)

theorem main : ∀ n : ℕ, 4 < n → ∃ m : ℕ, Good n m := by
  sorry

end OMA.S_oeis_a196779
