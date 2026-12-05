import Mathlib

/-!
# OEIS A306657: Primary Carmichael numbers with unbounded prime-factor counts

Sources: https://oeis.org/A306657 and https://arxiv.org/abs/1902.11283

A primary Carmichael number is a squarefree integer m > 1 whose base-p
digit sum equals p for each prime divisor p of m. The sequence indexes
the least such number by its number of prime factors. Its infinitude
means that infinitely many prime-factor counts admit such a number.
-/

namespace OMA.S_oeis_a306657

def IsPrimary (m : ℕ) : Prop :=
  1 < m ∧ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (Nat.digits p m).sum = p

theorem main : Set.Infinite {k : ℕ |
    3 ≤ k ∧ ∃ m : ℕ, IsPrimary m ∧ m.primeFactors.card = k} := by
  sorry

end OMA.S_oeis_a306657
