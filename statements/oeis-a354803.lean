import Mathlib

/-!
# OEIS A354803: Coprime neighbors with distinct adjacent products

Source: https://oeis.org/A354803
Credit: Sudharsan Rajendiran

A354803: a(1) = 1; for n > 1, a(n) is the smallest positive number that is coprime to a(n-1)
and such that the product a(n) * a(n-1) is distinct from all previous products a(i) * a(i-1),
i = 2..n-1. Data: 1, 1, 2, 3, 1, 4, 3, 5, 1, 7, ....

Scott R. Shannon (2022): the sequence is conjectured to be a permutation of the positive
integers. Terms repeat (a(1) = a(2) = a(5) = 1), so the claim cannot mean injectivity; we state the
intended reading, consistent with the data and the entry's remark on the smallest number not yet
to have appeared: every positive integer appears in the sequence.

Conventions: terms k is the list a(k+1), a(k), ..., a(1) (newest first); the next term is the
least m > 0 coprime to the newest term whose product with it is not among the products of
adjacent pairs so far (such m always exists, e.g. a large prime). a n = head of terms (n-1).
-/

namespace OMA.S_oeis_a354803

/-- The products of adjacent terms of a list. -/
def prods (l : List ℕ) : List ℕ := (l.zip l.tail).map fun p => p.1 * p.2

/-- The next term after the terms l (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ Nat.Coprime m (l.headD 0) ∧ m * l.headD 0 ∉ prods l}

/-- terms k = [a(k+1), ..., a(1)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A354803(n) for n >= 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a354803
