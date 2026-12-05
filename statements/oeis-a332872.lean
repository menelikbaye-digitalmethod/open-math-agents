import Mathlib

/-!
# A332872: Number of ordered set partitions of {1..n} where no element of any block is greater than any element of a non-adjacent consecutive block.

Source: https://oeis.org/A332872 (OEIS Foundation, CC BY-SA 4.0)
Credit: @EmadY

Entry (Gus Wiseman), offset 0. Data: 1, 1, 3, 10, 34, 116, 396, 1352, 4616, 15760.
Comment in the entry: "Conjectured to be the same as A007052, shifted right once."

Formalization notes:
* The elements 1..n are written 0..n-1. An ordered set partition (B_0, ..., B_{k-1}) of them
  into k nonempty blocks is encoded by the surjection `f : Fin n → Fin k` sending each element to
  the index of its block; this is a bijection between ordered set partitions into k blocks and
  surjections onto `Fin k`.
* A block B_j is non-adjacent and consecutive to B_i when it comes later and is not the next
  block, that is j >= i + 2. The condition says that no element of B_i is greater than any element
  of B_j for all such i, j. This reading reproduces the examples and the data of the entry
  (brute force for n <= 7); the narrower reading with only j = i + 2 would give 35 at n = 4.
* a(n) sums over the number of blocks k; a surjection from `Fin n` onto `Fin k` forces k <= n, so
  k ranges over 0..n. For n = 0 the empty partition gives a(0) = 1, as in the entry.
* A007052 is the "Number of order-consecutive partitions of n" (offset 0). It is formalized by the
  formula given first in its entry: a(0) = 1, a(1) = 3, a(n) = 4*a(n-1) - 2*a(n-2).
* "The same as A007052, shifted right once" means a(n) = A007052(n-1) for n >= 1, stated as
  a(n+1) = A007052(n) for all n >= 0.
-/

namespace OMA.S_oeis_a332872

/-- The ordered set partition encoded by `f` has no element of a block greater than an element
of a later, non-adjacent block. -/
def Good {n k : ℕ} (f : Fin n → Fin k) : Prop :=
  ∀ x y : Fin n, (f x).val + 2 ≤ (f y).val → ¬ (y < x)

instance {n k : ℕ} (f : Fin n → Fin k) : Decidable (Good f) := by
  unfold Good; infer_instance

/-- A332872(n): the number of such ordered set partitions of an n-element set. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f ∧ Good f)).card

/-- A007052, by the recurrence in its entry. -/
def A007052 : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | n + 2 => 4 * A007052 (n + 1) - 2 * A007052 n

/-- Wiseman's conjecture: A332872 is A007052 shifted right once. -/
theorem main : ∀ n : ℕ, (a (n + 1) : ℤ) = A007052 n := by
  sorry

end OMA.S_oeis_a332872
