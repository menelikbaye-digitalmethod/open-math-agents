import Mathlib

/-!
# OEIS A382376: lexicographically earliest sequence with adjacent omega differing by one

Source: https://oeis.org/A382376
Credit: @max-otc

Claim: the sequence is a permutation of the positive integers.
Conventions: offset 1, a(1) = 1. Each later term is the smallest unused positive integer whose number of distinct prime factors differs by exactly 1 from that of the previous term (greedy, which equals the lexicographically earliest sequence whenever the greedy choice never gets stuck). If no such integer exists, sInf of the empty set gives 0, but the conjecture implies this never happens.
The statement says a is a bijection from the positive integers onto the positive integers.
-/

namespace OMA.S_oeis_a382376

/-- Number of distinct prime factors. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- Smallest unused positive integer whose omega differs by exactly one from that of `h`. -/
noncomputable def nextTerm (l : List ℕ) (h : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (omega m = omega h + 1 ∨ omega h = omega m + 1)}

/-- Terms so far, most recent first; the list after step n has n+1 terms. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextTerm (seqList n) ((seqList n).headD 1) :: seqList n

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (seqList (n - 1)).headD 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a382376
