import Mathlib

/-!
# OEIS A281196: numbers m with pi(5*m) = m + 5

Source: https://oeis.org/A281196

Credit: @max-otc

The sequence lists the m with A247600(m... n) = 5, equivalently the m with pi(5*m) = m + 5, where pi is Nat.primeCounting.
Conjecture on the site: the sequence has just 22 terms (9, 10, ..., 41 as listed).
Stated here: the set of m with pi(5*m) = m + 5 is finite and has exactly 22 elements.
Convention: m = 0 gives pi(0) = 0 ≠ 5, so it is never in the set; the offset is 1.
-/

namespace OMA.S_oeis_a281196

/-- `P m` holds when the number of primes up to `5*m` equals `m + 5`. -/
abbrev P (m : ℕ) : Prop := Nat.primeCounting (5 * m) = m + 5

theorem main : {m : ℕ | P m}.Finite ∧ {m : ℕ | P m}.ncard = 22 := by
  sorry

end OMA.S_oeis_a281196
