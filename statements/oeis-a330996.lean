import Mathlib

/-!
# A330996: Nearest integer to P(n)/Q(n) = A000041(n)/A000009(n).

Source: https://oeis.org/A330996
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A330996 (Gus Wiseman, Jan 08 2020), second sentence of
the comment: More generally, the rational sequence A000041(n)/A000009(n) is nondecreasing for n >
5.

Conventions:
* The sequence has offset 0 (data 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, ...).
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `p`).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* The quotients are taken in `ℚ`; nondecreasing for n > 5 says p(n)/q(n) <= p(n+1)/q(n+1) for
  every n > 5.
-/

namespace OMA.S_oeis_a330996

/-- p(n), the number of partitions of n. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- The conjecture recorded in A330996. -/
theorem main : ∀ n : ℕ, 5 < n → (p n : ℚ) / q n ≤ (p (n + 1) : ℚ) / q (n + 1) := by
  sorry

end OMA.S_oeis_a330996
