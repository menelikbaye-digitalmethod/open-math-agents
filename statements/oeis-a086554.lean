import Mathlib

/-!
# OEIS A086554: greedy sequence where every (n-1)-subset product plus 1 is prime

Source: https://oeis.org/A086554

Credit: @max-otc

Claim: the sequence is finite, i.e. the greedy construction eventually gets stuck.
Conventions: a(1) = 1; for n > 1, a(n) is the least number not used earlier such that, for the
n-element set of terms a(1..n), every (n-1)-element subset has product P with P+1 prime.
The chain of sets T n = {a(1),...,a(n+1)} is built with sInf; finiteness is stated as the
existence of a stage where no admissible next term exists.
-/

namespace OMA.S_oeis_a086554

/-- Every (card-1)-subset of S has product plus one prime. -/
def good (S : Finset ℕ) : Prop :=
  ∀ s ∈ S.powersetCard (S.card - 1), Nat.Prime ((∏ x ∈ s, x) + 1)

/-- The set of admissible next terms after the set T. -/
def cand (T : Finset ℕ) : Set ℕ := {k | k ∉ T ∧ good (insert k T)}

/-- The greedy chain of term sets: T 0 = {1}, then adjoin the least admissible term. -/
noncomputable def T : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => insert (sInf (cand (T n))) (T n)

/-- The sequence is finite: at some stage no admissible next term exists. -/
theorem main : ∃ n, cand (T n) = ∅ := by
  sorry

end OMA.S_oeis_a086554
