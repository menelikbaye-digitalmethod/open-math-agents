import Mathlib

/-!
# OEIS A381242: no term is a substring of a product of two terms

Source: https://oeis.org/A381242
Credit: @max-otc

The sequence is the lexicographically earliest sequence of distinct terms greater than 1 such that no term is a decimal substring of the product of any two terms (the two terms may be equal).
Offset is 1. The condition is hereditary, so the greedy choice (least admissible new term) gives the lexicographically earliest sequence.
Claim (the site's conjecture): the digit 9 never appears in any term.
-/

namespace OMA.S_oeis_a381242

/-- A finite list of numbers is admissible if no element has its decimal digits as a contiguous substring of the decimal digits of a product of two elements (possibly equal). Digits are little-endian on both sides, which preserves the infix relation. -/
def Valid (L : List ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ¬ (Nat.digits 10 x).IsInfix (Nat.digits 10 (y * z))

/-- The next term after the list L of earlier terms: the least k > 1 not in L such that k :: L is admissible. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ k ∉ L ∧ Valid (k :: L)}

/-- The list of the first n terms of the sequence. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next (terms n)]

/-- A381242 with offset 1: a n is the n-th term for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := next (terms (n - 1))

theorem main : ∀ n ≥ 1, 9 ∉ Nat.digits 10 (a n) := by
  sorry

end OMA.S_oeis_a381242
