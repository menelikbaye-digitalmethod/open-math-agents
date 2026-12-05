import Mathlib

/-!
# A228730: earliest sequence of distinct numbers whose consecutive sums are palindromes

Source: https://oeis.org/A228730
Credit: @PieLord757

Name: Lexicographically earliest sequence of distinct nonnegative integers such that the sum of two
consecutive terms is a palindrome in base 10. Offset 0.

Conjecture (in the comments): Conjectured to be a permutation of the nonnegative integers.

Conventions:
* A palindrome in base 10 is a natural number whose decimal digit list equals its reverse.
* The sequence is built greedily: a(0) = 0 and a(n+1) is the least unused m with a(n) + m a
  palindrome. A choice always exists (there are infinitely many palindromes above a(n) and only
  finitely many used values), so greedy never gets stuck and gives the lexicographically earliest
  sequence (this reproduces the data).
* "a permutation of the nonnegative integers" is `Function.Bijective a`.
-/

namespace OMA.S_oeis_a228730

/-- `x` is a palindrome in base 10. -/
def IsPal (x : ℕ) : Prop := (Nat.digits 10 x).reverse = Nat.digits 10 x

/-- The terms a(0), ..., a(n). -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let p := pre n
    p ++ [sInf {m : ℕ | m ∉ p ∧ IsPal (p.getLastD 0 + m)}]

/-- A228730(n). -/
noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

/-- The conjecture: a is a permutation of the nonnegative integers. -/
theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a228730
