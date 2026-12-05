import Mathlib

/-!
# A274733: Number of odd partitions in the multiset of intersections of the set of partitions of n with itself three times; also number of distinct partitions in that multiset.

Source: https://oeis.org/A274733 (OEIS Foundation, CC BY-SA 4.0)
Credit: @EmadY

Entry (George Beck), offset 1. Data: 1, 1, 8, 26, 123, 334, 1295, 3222, 10172, 25300, ...
Comment in the entry: "By numerical experimentation, it seems a(n) is the convolution of
A000009 (with offset 1) and A260664. (conjectured)"

Formalization notes:
* A partition of n is a `Nat.Partition n`, with its parts as the multiset `parts`. The multiset
  intersection (`∩` on multisets) keeps each part size with the smallest of its multiplicities.
* The entry forms the p(n) X p(n) X p(n) array M of the intersections μ ∩ ν ∩ ρ over all ordered
  triples (μ, ν, ρ) of partitions of n, ignores the empty intersections, and counts the entries
  of M that are odd partitions. So a(n) is the number of ordered triples whose intersection is
  nonempty and has only odd parts. (By Corteel, Savage, Wilf and Zeilberger, counting the entries
  that are partitions into distinct parts gives the same numbers; the statement uses the first
  description.)
* A000009(k) is the number of partitions of k into distinct parts (`Nat.Partition.distincts`).
* A260664(k) is the number of ordered triples of partitions of k with no common parts, i.e. no
  part size occurs in all three (their part multisets have empty intersection). This is the
  reading of the Corteel-Savage-Wilf-Zeilberger sieve cited there, and it reproduces the data of
  A260664 (for example 6 at k = 2, where no triple of partitions of 2 is pairwise disjoint).
* "The convolution of A000009 (with offset 1) and A260664" is read as
  a(n) = Sum_{k=1..n} A000009(k) * A260664(n - k), the convolution with the k = 0 term of
  A000009 left out, as in the sibling entry A274521. This reading reproduces the data terms of
  the entry (brute force for n <= 9).
-/

namespace OMA.S_oeis_a274733

/-- The multiset intersection of the parts of `μ`, `ν` and `ρ` is a nonempty partition into odd
parts. -/
def OddInter {n : ℕ} (μ ν ρ : Nat.Partition n) : Prop :=
  μ.parts ∩ ν.parts ∩ ρ.parts ≠ 0 ∧ ∀ i ∈ μ.parts ∩ ν.parts ∩ ρ.parts, Odd i

instance {n : ℕ} (μ ν ρ : Nat.Partition n) : Decidable (OddInter μ ν ρ) := by
  unfold OddInter; infer_instance

/-- A274733(n): the number of ordered triples of partitions of `n` whose intersection is a
nonempty partition into odd parts. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n × Nat.Partition n × Nat.Partition n =>
    OddInter p.1 p.2.1 p.2.2)).card

/-- A000009(k): the number of partitions of `k` into distinct parts. -/
def A000009 (k : ℕ) : ℕ := (Nat.Partition.distincts k).card

/-- A260664(k): the number of ordered triples of partitions of `k` with no common parts. -/
def A260664 (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition k × Nat.Partition k × Nat.Partition k =>
    p.1.parts ∩ p.2.1.parts ∩ p.2.2.parts = 0)).card

/-- Beck's conjecture: A274733 is the convolution of A000009 (from index 1) and A260664. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.Icc 1 n, A000009 k * A260664 (n - k) := by
  sorry

end OMA.S_oeis_a274733
