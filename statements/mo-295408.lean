import Mathlib

/-!
# Equal-size partitions of a multiset

Source: https://mathoverflow.net/questions/295408
Credit: @MBMMurad

For n < m, a set of size nm has at least as many partitions into m blocks of size n as into n
blocks of size m. The question: does this still hold for a multiset of size nm, where a
partition is a multiset partition (each element appears in total as often as in the original
multiset)? We state the positive answer, for 0 < n < m.

Conventions: the multiset is given by a list `xs` of natural numbers (its elements with
repetition; any finite multiset can be relabeled this way). A partition into `k` blocks of size
`b` is a multiset of `k` multisets, each of cardinality `b`, whose sum is the multiset of `xs`;
blocks are unordered and may repeat. We enumerate them by assigning each position of `xs` a block
label and then forgetting the labels, so each multiset partition is counted once.
-/

namespace OMA.S_mo_295408

/-- The block with label `j` under the assignment `f` of positions to labels. -/
def partAt (xs : List ℕ) {k : ℕ} (f : Fin xs.length → Fin k) (j : Fin k) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin xs.length)).filter (fun i => f i = j)).val.map xs.get

/-- All multiset partitions of `xs` into `k` blocks of cardinality `b`. -/
def equalPartitions (xs : List ℕ) (k b : ℕ) : Finset (Multiset (Multiset ℕ)) :=
  ((Finset.univ : Finset (Fin xs.length → Fin k)).filter
    (fun f => ∀ j : Fin k, (partAt xs f j).card = b)).image
      (fun f => (Finset.univ : Finset (Fin k)).val.map (partAt xs f))

/-- The number of multiset partitions of `xs` into `k` blocks of cardinality `b`. -/
def countPartitions (xs : List ℕ) (k b : ℕ) : ℕ :=
  (equalPartitions xs k b).card

/-- For 0 < n < m and a multiset of size nm: (n blocks of size m) ≤ (m blocks of size n). -/
theorem main : ∀ (n m : ℕ) (xs : List ℕ),
    0 < n → n < m → xs.length = n * m →
      countPartitions xs n m ≤ countPartitions xs m n := by
  sorry

end OMA.S_mo_295408
