import Mathlib

/-!
# A268188: Durfee squares of no-leg partitions

Source: https://oeis.org/A268188
Name: Sum of the sizes of the Durfee squares of all no-leg partitions of n (or of all no-arm
partitions of n). Entry by Emeric Deutsch, Jan 29 2016.

Conjecture (from the entry): "Conjecture: also a(n) is the number of parts in the partitions
of n whose parts differ by at least 2. For example, for n = 5, these partitions are 5, 41 with
3 parts in all. - George Beck, Apr 22 2017"
The entry adds: "George E. Andrews informed me that this is part of the common interpretation
of the Rogers-Ramanujan identities."

Formalization notes.
* Offset 1, so the claim is stated for every n ≥ 1. Partitions of n are Mathlib's
  `Nat.Partition n` (a multiset of positive parts with sum n).
* `durfee p` is the size of the Durfee square: the largest d such that at least d parts of p
  are at least d (d ranges over 0..n, which contains every such d).
* The leg of p is the part of the diagram below the Durfee square, so p has no leg exactly
  when its number of parts equals the size of its Durfee square (`NoLeg`). The entry's
  example: the no-leg partitions of 9 are [9], [7,2], [6,3], [5,4], [3,3,3].
* `a n` is the sum of `durfee p` over the no-leg partitions p of n. The no-arm description in
  the name is the conjugate family and gives the same number; it is not used.
* Parts differ by at least 2 (`DiffTwo`): no part is repeated, and any two distinct parts
  x < y satisfy x + 2 ≤ y. The right side sums the number of parts over these partitions.
* Data a(1..12) = 1, 1, 1, 3, 3, 5, 5, 7, 10, 12, 15, 20 was reproduced by `decide` on a
  list-level copy of these predicates.
-/

namespace OMA.S_oeis_a268188

/-- Size of the Durfee square of `p`: the largest `d` with at least `d` parts `≥ d`. -/
def durfee {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.range (n + 1)).filter (fun d => d ≤ (p.parts.filter (fun x => d ≤ x)).card)).sup id

/-- `p` has no leg: its number of parts equals the size of its Durfee square. -/
abbrev NoLeg {n : ℕ} (p : n.Partition) : Prop := p.parts.card = durfee p

/-- The parts of `p` differ by at least 2. -/
abbrev DiffTwo {n : ℕ} (p : n.Partition) : Prop :=
  p.parts.Nodup ∧ ∀ x ∈ p.parts, ∀ y ∈ p.parts, x < y → x + 2 ≤ y

/-- A268188(n): sum of the Durfee square sizes of the no-leg partitions of `n`. -/
def a (n : ℕ) : ℕ := ∑ p ∈ Finset.univ.filter (fun p : n.Partition => NoLeg p), durfee p

theorem main : ∀ n : ℕ, 1 ≤ n → a n =
    ∑ p ∈ Finset.univ.filter (fun p : n.Partition => DiffTwo p), p.parts.card := by
  sorry

end OMA.S_oeis_a268188
