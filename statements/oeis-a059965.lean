import Mathlib

/-!
# A059965: Goldbach's three-prime conjecture

Source: https://oeis.org/A059965
Credit: @stoyanov-x

The source states Goldbach's conjecture that every integer greater than 5 is
the sum of three primes. The examples count repetitions, so the three primes
are not required to be distinct.
-/

namespace OMA.S_oeis_a059965

theorem main :
    ∀ n : ℕ, 5 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  sorry

end OMA.S_oeis_a059965
