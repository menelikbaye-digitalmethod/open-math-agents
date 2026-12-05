import Mathlib

/-!
# OEIS A331912: ratio conjecture with A331784

Source: https://oeis.org/A331912
Credit: @max-otc

Conjecture: a(n)/A331784(n) tends to 1 as n tends to infinity, where a is A331912 and A331784 is its counting-multiplicity variant.
Conventions: offset 1. Both sequences are built greedily as increasing sequences. Each new term is the least k above the previous term such that the prime indices of k already among the earlier terms number at most one. A331912 counts distinct prime indices; A331784 counts them with multiplicity.
The prime index of a prime p is Nat.primeCounting p. The number 1 has no prime indices.
Increasing is equivalent to lexicographically earliest with distinct terms, since a skipped number stays excluded as the sequence grows.
-/

namespace OMA.S_oeis_a331912

/-- Greedy list of the first n terms, given an admissibility predicate on a candidate and the earlier terms. -/
noncomputable def gen (ok : ℕ → List ℕ → Prop) : ℕ → List ℕ
  | 0 => []
  | n + 1 => gen ok n ++ [sInf {k | (gen ok n).getLastD 0 < k ∧ 0 < k ∧ ok k (gen ok n)}]

/-- A331912 condition: at most one distinct prime index of k lies in the list. -/
def okDistinct (k : ℕ) (l : List ℕ) : Prop :=
  ((k.primeFactors).filter (fun p => Nat.primeCounting p ∈ l)).card ≤ 1

/-- A331784 condition: at most one prime index of k, counted with multiplicity, lies in the list. -/
noncomputable def okMult (k : ℕ) (l : List ℕ) : Prop :=
  (∑ p ∈ k.primeFactors.filter (fun p => Nat.primeCounting p ∈ l), k.factorization p) ≤ 1

/-- A331912(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (gen okDistinct n).getLastD 0

/-- A331784(n), n ≥ 1. -/
noncomputable def b (n : ℕ) : ℕ := (gen okMult n).getLastD 0

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a331912
