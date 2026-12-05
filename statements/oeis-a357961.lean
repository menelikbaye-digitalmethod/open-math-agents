import Mathlib

/-!
# OEIS A357961: a(n+1) is the k-th unused positive number, k the Hamming weight of a(n)

Source: https://oeis.org/A357961
Credit: Sudharsan Rajendiran

A357961 (offset 1): `a(1) = 1`, and for `n > 0`, `a(n+1)` is the `k`-th positive number not yet in
the sequence, where `k` is the Hamming weight (number of 1-bits) of `a(n)`. The entry proves
that this is a permutation of the positive integers, and Thomas Scheuerle conjectured (Oct 22 2022)
that this
permutation has only finite cycles. We state: for every `n ≥ 1` some iterate `a^[k] n` with
`k ≥ 1` returns to `n`.

Conventions: `terms k` is the list `[a(k+1), ..., a(1)]` (newest first). The next term after `l` is
`Nat.nth (fun m => 0 < m ∧ m ∉ l) (w - 1)` (`Nat.nth` is 0-indexed, so this is the `w`-th unused
positive number), where `w` is the Hamming weight of the head of `l`, computed as the sum of the
binary digits; all terms are positive, so `w ≥ 1`. `a n` for `n ≥ 1` is the head of
`terms (n - 1)`; the value at `0` is junk and the conjecture concerns `n ≥ 1` only.
-/

namespace OMA.S_oeis_a357961

/-- The Hamming weight of `m` (A000120). -/
def weight (m : ℕ) : ℕ := (Nat.digits 2 m).sum

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ m ∉ l) (weight (l.headD 0) - 1)

/-- `terms k = [a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A357961(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ a^[k] n = n := by
  sorry

end OMA.S_oeis_a357961
