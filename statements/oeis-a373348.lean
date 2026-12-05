import Mathlib

/-!
# OEIS A373348: squarefree k such that some k-digit multiple of k has k divisors

Source: https://oeis.org/A373348

Credit: @max-otc

Claim: the semiprime terms of A373348 are exactly 206 = 2*103 and 500015 = 5*100003.
Conventions: k is a term iff k is squarefree and some m with 10^(k-1) ≤ m < 10^k is a multiple of k
and has exactly k divisors. Semiprime means squarefree with exactly 2 distinct prime factors.
The OEIS comment says these are the only semiprime terms (stated here as a biconditional).
-/

namespace OMA.S_oeis_a373348

/-- k is a term of A373348: squarefree, and there is a k-digit multiple of k with k divisors. -/
def IsTerm (k : ℕ) : Prop :=
  Squarefree k ∧ ∃ m ∈ Finset.Ico (10 ^ (k - 1)) (10 ^ k), k ∣ m ∧ (Nat.divisors m).card = k

instance : DecidablePred IsTerm := by
  unfold IsTerm
  infer_instance

theorem main : ∀ k : ℕ, (IsTerm k ∧ k.primeFactors.card = 2) ↔ (k = 206 ∨ k = 500015) := by
  sorry

end OMA.S_oeis_a373348
