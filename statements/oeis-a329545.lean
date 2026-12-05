import Mathlib

/-!
# OEIS A329545: add the even terms, subtract the odd ones, always a palindrome

Source: https://oeis.org/A329545
Credit: Sudharsan Rajendiran

A329545: after `a(1) = 1`, add the even terms and subtract the odd ones; the running result must
always be a (nonnegative) palindrome. This is the lexicographically earliest sequence of distinct
positive integers with this property. Chai Wah Wu (December 2019) conjectures that the sequence is
a permutation of the positive integers not in A104444 (numbers that are not the difference of two
palindromes, 0 counting as a palindrome).

Conventions: a palindrome is `m : ℕ` with `(Nat.digits 10 m).reverse = Nat.digits 10 m` (so 0 is a
palindrome). The running result is computed in `ℤ`: `a(1) = 1` contributes `+1` and every later
term `v` contributes `v` if `v` is even and `-v` if `v` is odd; it must be `≥ 0` and a palindrome.
The sequence is built greedily: `terms k = [a(k+1), ..., a(1)]` (newest first) and the next term is
the least admissible unused positive integer (`sInf`); this reproduces the first 10000 b-file
terms. A104444 is `{m | ¬ ∃ x y, Pal x ∧ Pal y ∧ x = m + y}`. The conjecture is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 0 < m ∧ m ∉ A104444}`.
-/

namespace OMA.S_oeis_a329545

/-- Decimal palindromes (0 included). -/
def Pal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- Contribution of a term after the first: `+v` if even, `-v` if odd. -/
def signed (v : ℕ) : ℤ := if v % 2 = 0 then (v : ℤ) else -(v : ℤ)

/-- The running result for the list `l = [a(k), ..., a(1)]` (newest first, last entry `a(1) = 1`). -/
def total (l : List ℕ) : ℤ := (l.dropLast.map signed).sum + 1

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {v | 0 < v ∧ v ∉ l ∧ 0 ≤ total l + signed v ∧ Pal (total l + signed v).toNat}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A329545(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- A104444: numbers that are not the difference of two palindromes. -/
def A104444 : Set ℕ := {m | ¬ ∃ x y, Pal x ∧ Pal y ∧ x = m + y}

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 0 < m ∧ m ∉ A104444} := by
  sorry

end OMA.S_oeis_a329545
