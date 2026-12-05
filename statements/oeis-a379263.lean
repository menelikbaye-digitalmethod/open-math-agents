import Mathlib

/-!
# OEIS A379263: Yellowstone-type sequence, prime to a(n-3) but not to a(n-2)*a(n-1)

Source: https://oeis.org/A379263
Credit: Sudharsan Rajendiran

A379263 (offset 1): `a(n) = n` for `1 ≤ n ≤ 3`; for `n > 3`, `a(n)` is the smallest positive integer
not already in the sequence which is coprime to `a(n-3)` but not coprime to `a(n-2)*a(n-1)`. The OEIS
entry conjectures that the sequence is a permutation of the positive integers, with the primes
appearing in increasing order.

Conventions: the next term is the `sInf` of the set of admissible `k` (the entry shows this set is
always nonempty). `terms k` lists the first `k + 3` terms, newest first, so for `n ≥ 1` the term
`a n` is the head of `terms (n - 3)` when `n ≥ 3`, and `a 1 = 1`, `a 2 = 2`; `a 0 = 0` is a
placeholder outside the offset. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; primes in order means that for `1 ≤ i < j` with `a i` and
`a j` both prime, `a i < a j`.
-/

namespace OMA.S_oeis_a379263

/-- The term following the earlier terms `l` (listed newest first, so `l = a(n-1) :: a(n-2) ::
a(n-3) :: ...`). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 2 0) ∧
    ¬ Nat.Coprime k (l.getD 1 0 * l.getD 0 0)}

/-- The first `k + 3` terms of A379263, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A379263(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 2 else (terms (n - 3)).headD 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a379263
