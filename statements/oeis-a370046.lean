import Mathlib

/-!
# OEIS A370046: least unused number whose binary value is a substring of the running sum

Source: https://oeis.org/A370046
Credit: Sudharsan Rajendiran

A370046 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive
number whose binary value is a substring of the binary value of the sum of all previous terms. It
starts `1, 2, 3, 6, 4, 8, 12, 9, 5, 18, ...`. The entry conjectures that the sequence is a
permutation of the positive numbers.

Conventions: the binary value of `m` is its list of binary digits without leading zeros, most
significant first: `(Nat.digits 2 m).reverse`; a substring is a contiguous sublist (`List.IsInfix`).
The candidate set is never empty (the sum of the previous terms is itself unused, being larger than
each of them), and the next term is its `sInf`. `terms k` lists `a(1), ..., a(k+2)`, newest first,
and `a n := (terms (n - 2)).headD 0` for `n ≥ 2`, with `a 1 = 1` (`a 0 = 0` is a placeholder outside
the offset). This reproduces the first 3000 terms of the b-file. A permutation of the positive
integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a370046

/-- The binary digits of `m`, most significant first. -/
def bin (m : ℕ) : List ℕ := (Nat.digits 2 m).reverse

/-- The term following the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ List.IsInfix (bin k) (bin l.sum)}

/-- `terms k` lists `a(1), ..., a(k+2)`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A370046(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else (terms (n - 2)).headD 0

/-- Conjecture: A370046 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a370046
