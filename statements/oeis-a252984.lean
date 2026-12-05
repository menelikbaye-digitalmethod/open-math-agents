import Mathlib

/-!
# OEIS A252984: sum divides product permutation starting with 4

Source: https://oeis.org/A252984
Credit: Sudharsan Rajendiran

A252984: a(0) = 4, and a(n) is the smallest number not already in the sequence such that the sum of
the terms so far divides their product. The entry conjectures that it is a permutation of the
natural numbers (here the positive integers; 0 never occurs). We state: the sequence is injective
and every positive integer occurs in it.

Conventions: following the PARI program of the entry (which produces the data), the sum and the
product include a(0) = 4: a(n) is the least m ≥ 1 not among a(0), ..., a(n-1) with
(a(0) + ... + a(n-1) + m) dividing a(0) * ... * a(n-1) * m. (With the sums starting at k = 1, as
literally written in the name, a(1) would be 1, contradicting the data a(1) = 12.) The terms are
built as a list; a is 0-based.
-/

namespace OMA.S_oeis_a252984

/-- The next term after the list L of earlier terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ (L.sum + m) ∣ L.prod * m}

/-- The first k + 1 terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [4]
  | k + 1 => tab k ++ [next (tab k)]

/-- A252984(k), 0-based. -/
noncomputable def a (k : ℕ) : ℕ := (tab k).getD k 0

theorem main : Function.Injective a ∧ ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, a k = m := by
  sorry

end OMA.S_oeis_a252984
