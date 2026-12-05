import Mathlib

/-!
# OEIS A356886: a Doudna-like sequence built from odd prime multiples

Source: https://oeis.org/A356886
Credit: Sudharsan Rajendiran

A356886 (offset 1): write `n` as `2^m - k`, where `2^m` is the least power of 2 such that
`2^m ≥ n`. If `k = 0` then `a(n) = n`, and if `k > 0`, `a(n)` is the smallest odd prime multiple of
`a(k)` that is not already a term (1, 2, 3, 4, 9, 6, 5, 8, 15, 18, ...). The entry conjectures that
the sequence is a permutation of the positive integers in which the primes appear in order. We state
both parts.

Conventions: `m = Nat.clog 2 n` (the least `m` with `n ≤ 2^m`); an odd prime multiple of `x` is
`p x` with `p` an odd prime; not already a term means not among `a(1), ..., a(n-1)`. The terms are
kept as a list, newest first: `terms j` holds `a(1), ..., a(j+1)`, and the next index is
`n = j + 2`; since `k < n`, `a(k)` is already in the list. `a 0 = 0` is a placeholder outside the
offset. Primes in order means: if `1 ≤ i < j` and `a i`, `a j` are prime then `a i < a j`.
-/

namespace OMA.S_oeis_a356886

/-- The term with index `n`, given the earlier terms `l = [a(n-1), ..., a(1)]`. -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  if 2 ^ Nat.clog 2 n - n = 0 then n
  else sInf {v : ℕ | v ∉ l ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    v = p * l.reverse.getD (2 ^ Nat.clog 2 n - n - 1) 0}

/-- `terms j = [a(j+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => next (j + 2) (terms j) :: terms j

/-- A356886(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j) := by
  sorry

end OMA.S_oeis_a356886
