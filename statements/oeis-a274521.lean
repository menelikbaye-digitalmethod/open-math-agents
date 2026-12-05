import Mathlib

/-!
# A274521: Number of odd partitions in the multiset of intersections of the set of partitions of n with itself; also number of distinct partitions in that multiset.

Source: https://oeis.org/A274521 (OEIS Foundation, CC BY-SA 4.0)
Credit: @EmadY

Entry (George Beck), offset 1. Data: 1, 1, 4, 8, 23, 44, 107, 190, 406, 722, 1394, 2383, ...
Comment in the entry: "By numerical experimentation, it seems a(n) is the convolution of
A000009 (with offset 1) and A054440. (conjectured)"

Formalization notes:
* A partition of n is a `Nat.Partition n`, with its parts as the multiset `parts`. The multiset
  intersection of two partitions (`∩` on multisets) keeps each part size with the smaller of its
  two multiplicities.
* The entry forms the p(n) X p(n) matrix M of the intersections μ ∩ ν over all ordered pairs
  (μ, ν) of partitions of n, ignores the empty intersections, and counts the entries of M that
  are odd partitions. So a(n) is the number of ordered pairs (μ, ν) whose intersection is nonempty
  and has only odd parts. (By Corteel, Savage, Wilf and Zeilberger, counting the entries that are
  partitions into distinct parts gives the same numbers; the statement uses the first
  description.)
* A000009(k) is the number of partitions of k into distinct parts (`Nat.Partition.distincts`).
* A054440(k) is the number of ordered pairs of partitions of k with no common parts, i.e. whose
  part multisets have empty intersection.
* "The convolution of A000009 (with offset 1) and A054440" is read as
  a(n) = Sum_{k=1..n} A000009(k) * A054440(n - k), the convolution with the k = 0 term of
  A000009 left out. This reading reproduces the data terms of the entry (brute force for
  n <= 11); shifting A000009 to start at index 1 instead gives 3 at n = 3, not 4.
-/

namespace OMA.S_oeis_a274521

/-- The multiset intersection of the parts of `μ` and `ν` is a nonempty partition into odd
parts. -/
def OddInter {n : ℕ} (μ ν : Nat.Partition n) : Prop :=
  μ.parts ∩ ν.parts ≠ 0 ∧ ∀ i ∈ μ.parts ∩ ν.parts, Odd i

instance {n : ℕ} (μ ν : Nat.Partition n) : Decidable (OddInter μ ν) := by
  unfold OddInter; infer_instance

/-- A274521(n): the number of ordered pairs of partitions of `n` whose intersection is a
nonempty partition into odd parts. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n × Nat.Partition n => OddInter p.1 p.2)).card

/-- A000009(k): the number of partitions of `k` into distinct parts. -/
def A000009 (k : ℕ) : ℕ := (Nat.Partition.distincts k).card

/-- A054440(k): the number of ordered pairs of partitions of `k` with no common parts. -/
def A054440 (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition k × Nat.Partition k =>
    p.1.parts ∩ p.2.parts = 0)).card

/-- Beck's conjecture: A274521 is the convolution of A000009 (from index 1) and A054440. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.Icc 1 n, A000009 k * A054440 (n - k) := by
  sorry

end OMA.S_oeis_a274521
