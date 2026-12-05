import Mathlib

/-!
# A131937: a(1)=1; a(2)=4, a(n) = a(n-1) + (n-th positive integer which does not occur in sequence A131938).

Source: https://oeis.org/A131937
Credit: @sobrien032

Gregory Gerard Wojnar's conjecture (December 12, 2024, approved in revision 21):

"Conjecture: Starting with any infinite positive integer sequence A1(n) whose complement is also infinite, let B1(n) be the sequence of partial sums of the complement of sequence A1. Let A2(n) be the sequence of partial sums of the complement of sequence B1. Iteratively let B[k](n) be the sequence of partial sums of the complement of sequence A[k], and let A[k+1](n) be the sequence of partial sums of the complement of sequence B[k]. Call the stable iterative limit sequences A(n) and B(n), which are universal and do not depend upon the initial sequence A1(n). These two limiting sequences are conjectured to be A131938 and this A131937."

A131937 has OEIS offset 1,2 and A131938 has offset 1,1. Both sequences start at
position 1. The second offset fields record the positions of their first terms
of magnitude at least 2. Lean index `n` represents position `n + 1`. Lean stage
`k` likewise represents stage `k + 1`, with `aIter seed 0 = seed`.

The complement consists of the positive integers outside the range of the
sequence, listed in increasing order. A seed has one positive term at each
index and may contain repetitions. Each update takes the partial sums of the
complement of its input. An infinite complement gives strictly increasing
positive summands, so the partial sums have gaps of at least two from the second
term onward and their complement remains infinite.

The entries give simultaneous recurrences. A131938 starts with 2, 5 and adds
the n-th member of the complement of A131937 at each position n ≥ 3.
A131937 starts with 1, 4 and adds the n-th member of the complement of A131938
at each position n ≥ 3. The pair predicate records these definitions, with
infinite complements so that all the indicated members exist.

A stable iterative limit means eventual equality at each coordinate. Its
stabilization stage can depend on the seed and the coordinate. The two limits
are chosen before the seed, and their order is A131938 for A and A131937 for B.
This is the entry's only conjecture.
-/

namespace OMA.S_oeis_a131937

/-- The positive integers missing from the range of a sequence. -/
def positiveComplement (a : ℕ → ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ Set.range a}

/-- The term at zero-based index `n` in the increasing complement. -/
noncomputable def complementTerm (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ positiveComplement a) n

/-- The partial sums of the increasing positive complement. -/
noncomputable def step (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), complementTerm a i

noncomputable def aIter (seed : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => seed
  | k + 1 => step (step (aIter seed k))

noncomputable def bIter (seed : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  step (aIter seed k)

/-- The defining recurrences for A131938 and A131937, respectively. -/
def IsOEISPair (a b : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ a 1 = 5 ∧ b 0 = 1 ∧ b 1 = 4 ∧
    (positiveComplement a).Infinite ∧ (positiveComplement b).Infinite ∧
    ∀ n : ℕ, a (n + 2) = a (n + 1) + complementTerm b (n + 2) ∧
      b (n + 2) = b (n + 1) + complementTerm a (n + 2)

/-- Each coordinate of the iterates is eventually equal to that of the limit. -/
def Stabilizes (iterates : ℕ → ℕ → ℕ) (limit : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → iterates k n = limit n

theorem main :
    ∃ a b : ℕ → ℕ, IsOEISPair a b ∧
      ∀ seed : ℕ → ℕ, (∀ n, 0 < seed n) → (positiveComplement seed).Infinite →
        Stabilizes (aIter seed) a ∧ Stabilizes (bIter seed) b := by
  sorry

end OMA.S_oeis_a131937
