import Mathlib

/-!
# A252283: weaker conjecture, intersection of all the sequences is {2,5}

Source: https://oeis.org/A252283

Credit: @max-otc

For a prime p, s(p,k) is the odd part of the digit sum of p^k. For each prime q ≥ 5, let k be the
smallest k ≥ 1 with q ∣ s(p,k). The p-th sequence condition is s(p,k) = q. The claim: the primes p
satisfying this for every prime q ≥ 5 (the intersection of all the sequences) are exactly 2 and 5.
Convention: k ranges over k ≥ 1; if no such k exists for some q, p fails the condition.
Not stated here: the vaguer 'it seems we will be eventually left with 2 and 5' remark.
-/

namespace OMA.S_oeis_a252283

/-- Odd part of the base-10 digit sum of p^k. -/
def s (p k : ℕ) : ℕ :=
  let d := (Nat.digits 10 (p ^ k)).sum
  d / 2 ^ (padicValNat 2 d)

/-- The primes p such that for every prime q ≥ 5, the first k ≥ 1 with q ∣ s p k has s p k = q. -/
def good (p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q →
    ∃ k : ℕ, 1 ≤ k ∧ q ∣ s p k ∧ (∀ j : ℕ, 1 ≤ j → j < k → ¬ q ∣ s p j) ∧ s p k = q

theorem main : ∀ p : ℕ, p.Prime → (good p ↔ p = 2 ∨ p = 5) := by
  sorry

end OMA.S_oeis_a252283
