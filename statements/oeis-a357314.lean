import Mathlib

/-!
# OEIS A357314: second smallest palindromic continuation of the concatenation

Source: https://oeis.org/A357314
Credit: Sudharsan Rajendiran

a(1) = 1; for n ≥ 2, a(n) is the second smallest number `k` such that `k > a(n-1)` and the decimal
concatenation of a(1), ..., a(n-1), k is a palindrome. The OEIS entry (Gleb Ivanov, Sep 2022)
conjectures that the number of decimal digits A055642(a(n)) equals the tribonacci number
A000073(n+2) for all `n ≥ 1` (A000073: 0, 0, 1, 1, 2, 4, 7, 13, ...). We state this length claim.
(The entry's second, informal remark relating the digits of the concatenation to A305393 is not
stated here.)

Conventions: the decimal string of `x` is the list `(Nat.digits 10 x).reverse` (most significant digit
first); the concatenation of a list of numbers is the `flatMap` of these strings; a palindrome is a
digit list equal to its reverse. `terms m` is the list [a(1), ..., a(m+1)], and the second smallest
admissible `k` is `Nat.nth P 1` (0-indexed).
-/

namespace OMA.S_oeis_a357314

/-- The decimal digits of `x`, most significant first. -/
def dstr (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The decimal concatenation of the numbers in `l`, as a digit list. -/
def concat (l : List ℕ) : List ℕ := l.flatMap dstr

/-- `k` is admissible after the terms `l`: it exceeds the last term and the concatenation of
`l` followed by `k` is a palindrome. -/
def Admissible (l : List ℕ) (k : ℕ) : Prop :=
  l.getLastD 0 < k ∧ (concat (l ++ [k])).reverse = concat (l ++ [k])

/-- `terms m` is the list `[a(1), ..., a(m+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => terms m ++ [Nat.nth (Admissible (terms m)) 1]

/-- A357314(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- The tribonacci numbers A000073: 0, 0, 1, 1, 2, 4, 7, 13, ... -/
def trib : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => trib (n + 2) + trib (n + 1) + trib n

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.digits 10 (a n)).length = trib (n + 2) := by
  sorry

end OMA.S_oeis_a357314
