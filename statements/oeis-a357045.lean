import Mathlib

/-!
# OEIS A357045: distinct non-palindromes with palindromic sums of consecutive terms

Source: https://oeis.org/A357045
Credit: Sudharsan Rajendiran

A357045 is the lexicographically earliest sequence of distinct non-palindromic numbers such that
`a(n) + a(n+1)` is always a palindrome (offset 1; data 1, 10, 12, 21, 23, 32, 34, 43, 45, 54, ...).
The entry conjectures that the sequence contains all non-palindromic numbers.

Conventions: a palindrome is a number whose base-10 digit list equals its reverse (so 0 is a
palindrome). The listed data begin with `a(1) = 1`, so we take `a(1) = 1` as given and build the
later terms greedily: `a(n)` is the least non-palindrome not used before with `a(n-1) + a(n)` a
palindrome (this reproduces the data). Since 1 is a palindrome, the conjecture is the same whether
or not the initial 1 is regarded as a term. `terms k` is `[a(1), ..., a(k+1)]` in index order.
-/

namespace OMA.S_oeis_a357045

/-- `k` is a palindrome in base 10. -/
def Pal (k : ℕ) : Prop := Nat.digits 10 k = (Nat.digits 10 k).reverse

/-- The next term after the list `L = [a(1), ..., a(n-1)]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | ¬ Pal m ∧ m ∉ L ∧ Pal (L.getLastD 0 + m)}

/-- `terms k = [a(1), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => terms k ++ [next (terms k)]

/-- A357045(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : ∀ m : ℕ, ¬ Pal m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a357045
