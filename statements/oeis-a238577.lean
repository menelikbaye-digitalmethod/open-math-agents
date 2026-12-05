import Mathlib

/-!
# A238577: a(n) = |{0 < k <= n: p(n)*q(k)*r(k) + 1 is prime}|, where p(.), q(.) and r(.) are given by A000041, A000009 and A047967 respectively.

Source: https://oeis.org/A238577
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A238577 (Zhi-Wei Sun, Mar 01 2014), part (i), first
sentence: (i) a(n) > 0 for all n > 1, and a(n) = 1 only for n = 2, 3, 5, 20.

Conventions:
* The sequence has offset 1 (data 0, 1, 1, 2, 1, 2, 4, 3, 4, 3, 7, 4, ...).
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* r(.) is A047967: r(m) = p(m) - q(m), the number of partitions of m with at least one repeated
  part (helper `r`, an exact subtraction).
* `a n` is the number of k with 0 < k <= n such that p(n)*q(k)*r(k) + 1 is prime. The `a(n) = 1
  only for` part is rendered literally as an only-if.
* Only the first sentence of part (i) is formalized.
-/

namespace OMA.S_oeis_a238577

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- r(m) = p(m) - q(m) (A047967). -/
def r (m : ℕ) : ℕ := pt m - q m

/-- A238577. -/
def a (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => (pt n * q k * r k + 1).Prime)).card

/-- The conjecture recorded in A238577. -/
theorem main : ∀ n : ℕ, 1 < n → 0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20) := by
  sorry

end OMA.S_oeis_a238577
