import Mathlib

/-!
# OEIS A335407: anti-run permutations of the prime indices of n!

Source: https://oeis.org/A335407

Credit: @max-otc

Claim in words: a(n) is the number of anti-run permutations (no two adjacent equal parts) of the multiset of prime indices of n!. The site conjectures that a(n) = 0 exactly for n = 4 and n = 8.
Conventions: offset 0, so n ranges over all naturals and 0! = 1 has an empty multiset with a(0) = 1. The prime index of p is Nat.primeCounting p. Permutations are counted as distinct sequences (dedup).
Note: the data and the comment on the OEIS page give a(16) = 0, so the conjecture as stated appears false. It is stated exactly as the site gives it.
-/

namespace OMA.S_oeis_a335407

/-- A list has no two equal adjacent entries. -/
def IsAntiRun (l : List ℕ) : Prop :=
  ∀ i < l.length - 1, l.getD i 0 ≠ l.getD (i + 1) 0

instance (l : List ℕ) : Decidable (IsAntiRun l) := by
  unfold IsAntiRun
  infer_instance

/-- The multiset of prime indices of `m`, as a list with multiplicity. -/
def primeIndices (m : ℕ) : List ℕ :=
  m.primeFactorsList.map Nat.primeCounting

/-- Number of distinct anti-run permutations of the prime indices of `n!`. -/
def a (n : ℕ) : ℕ :=
  (((primeIndices n.factorial).permutations.dedup).filter (fun l => decide (IsAntiRun l))).length

/-- The site's conjecture: a(n) vanishes only at n = 4 and n = 8. -/
theorem main : ∀ n : ℕ, a n = 0 ↔ (n = 4 ∨ n = 8) := by
  sorry

end OMA.S_oeis_a335407
