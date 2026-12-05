import Mathlib

/-!
# OEIS A088280: noncomposites in A088279

Source: https://oeis.org/A088280
Credit: @max-otc

Claim (conjecture): the sequence A088280 is finite. A088280 lists the noncomposite terms (1 or a prime) of A088279.
A088279(n) is the smallest n-digit palindrome beginning with the digits of n. It is defined for n ≥ 1.
Conventions: the set of values is stated to be finite. Since a(n) has exactly n digits, the values are distinct, so this is the same as finiteness of the set of indices.
-/

namespace OMA.S_oeis_a088280

/-- A088279(n): the smallest palindrome with exactly n decimal digits whose leading digits are those of n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | (Nat.digits 10 m).length = n ∧
    (Nat.digits 10 m).reverse.take (Nat.digits 10 n).length = (Nat.digits 10 n).reverse ∧
    (Nat.digits 10 m).reverse = Nat.digits 10 m}

theorem main : Set.Finite {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a n = m ∧ (m = 1 ∨ m.Prime)} := by
  sorry

end OMA.S_oeis_a088280
