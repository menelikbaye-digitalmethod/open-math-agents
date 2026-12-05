import Mathlib

/-! The inverse image of a positive Carmichael value is a finite, explicitly
bounded divisor search. If the inverse image is nonempty, the primes occurring
in its elements are precisely those with predecessor dividing the value.

Source: https://mathoverflow.net/questions/407103
-/

namespace OMA.S_mo_407103

open ArithmeticFunction

def inverseFiber (m : ℕ) : Set ℕ := {n | carmichael n = m}

def occurringPrimes (m : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∃ n ∈ inverseFiber m, p ∣ n}

theorem main : ∀ m : ℕ, 0 < m →
    let bound := 2 * m * (m + 1).factorial
    let I := bound.divisors.filter (fun n => carmichael n = m)
    let P := (Finset.range (m + 2)).filter
      (fun p => p.Prime ∧ (p - 1) ∣ m ∧ I.Nonempty)
    (↑I : Set ℕ) = inverseFiber m ∧
    (↑P : Set ℕ) = occurringPrimes m ∧
    I.card ≤ bound.divisors.card ∧ P.card ≤ m ∧
    (∏ p ∈ P, p) ∣ (m + 1).factorial := by sorry

end OMA.S_mo_407103
