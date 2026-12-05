import Mathlib

/-!
# OEIS A343705: numbers with exactly three representations as a sum of five positive cubes

Source: https://oeis.org/A343705 (OEIS Foundation, CC BY-SA 4.0).

Entry A343705 consists of numbers that are the sum of five positive cubes in exactly three
ways. Its comments explain that the number of representations is expected to grow like a
positive multiple of `N^(2/3)`, so the sequence is very likely finite; whether it is finite is
described as an open question.

Formalization notes:
* A representation is an unordered multiset of five positive integer bases. This matches the
  entry's use of `combinations_with_replacement` and examples such as
  `827 = 1^3 + 4^3 + 5^3 + 5^3 + 8^3`, where repetitions are permitted and order is ignored.
* The theorem states the open finiteness assertion for numbers having exactly three such
  representations.
-/

namespace OMA.S_oeis_a343705

/-- Unordered representations of `n` as a sum of five positive cubes. -/
def representations (n : ℕ) : Set (Multiset ℕ) :=
  {s | s.card = 5 ∧ (∀ x ∈ s, 0 < x) ∧ (s.map (· ^ 3)).sum = n}

/-- The numbers having exactly three representations as a sum of five positive cubes form a
finite set. -/
theorem main : {n : ℕ | (representations n).ncard = 3}.Finite := by
  sorry

end OMA.S_oeis_a343705
