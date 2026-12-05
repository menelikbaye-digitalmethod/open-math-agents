import Mathlib

/-!
# An interpretation for n prod_(p | n) (1 - 3/p)?

Source: https://mathoverflow.net/questions/87915
Credit: @zarnab222-dev

The question states the obvious interpretation: for n >= 3 odd, n prod_(p | n) (1 - 3/p)
counts the number of classes i modulo n such that i, i+1 and i+2 are all coprime with n.
This states the case 3 <= n <= 500 of that assertion. Classes modulo n are represented by
i in range n; the product runs over the primes p <= n dividing n (the prime divisors of n)
and is computed in the rationals, with the count cast to the rationals.
-/

namespace OMA.S_mo_87915

theorem main : ∀ n ∈ Finset.Icc 3 500, Odd n →
    ((((Finset.range n).filter (fun i =>
        Nat.Coprime i n ∧ Nat.Coprime (i + 1) n ∧ Nat.Coprime (i + 2) n)).card : ℕ) : ℚ) =
      (n : ℚ) * ∏ p ∈ (Finset.range (n + 1)).filter (fun p => p ∣ n ∧ p.Prime),
        (1 - 3 / (p : ℚ)) := by
  sorry

end OMA.S_mo_87915
