import Mathlib

/-!
# OEIS A364364: a coprimality-driven least-unused sequence

Source: https://oeis.org/A364364
Credit: Sudharsan Rajendiran

A364364: for `n ≤ 3`, `a(n) = n`. For `n > 3` let `i, j, k = a(n-3), a(n-2), a(n-1)`. If `i, j, k`
are pairwise coprime, `a(n)` is the least unused number sharing a divisor (greater than 1) with `k`;
otherwise `a(n)` is the least unused number coprime to `j` (offset 1; data 1, 2, 3, 6, 4, 5, 7, 14, ...).
David James Sycamore (Jul 2023) conjectures that the sequence is a permutation of the positive
integers, with primes occurring in natural order. We state both as a conjunction: `Set.BijOn a` from
`{n | 1 ≤ n}` onto `{m | 1 ≤ m}`, and for indices `1 ≤ r, s` with `a r`, `a s` prime,
`a r < a s → r < s`.

Conventions: numbers are positive integers; `terms t` is the list `[a(1), ..., a(t+3)]` (oldest
first), and `a n = (terms n).getD (n - 1) 0` for `n ≥ 1` (`a 0` is junk). Least unused numbers are
taken with `sInf`.
-/

namespace OMA.S_oeis_a364364

/-- The next term after the list `l = [a(1), ..., a(n-1)]` (oldest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  let i := l.getD (l.length - 3) 0
  let j := l.getD (l.length - 2) 0
  let k := l.getLastD 0
  if Nat.Coprime i j ∧ Nat.Coprime j k ∧ Nat.Coprime i k then
    sInf {m | 0 < m ∧ m ∉ l ∧ ¬ Nat.Coprime m k}
  else
    sInf {m | 0 < m ∧ m ∉ l ∧ Nat.Coprime m j}

/-- `terms t = [a(1), ..., a(t+3)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | t + 1 => terms t ++ [next (terms t)]

/-- A364364(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (a r).Prime → (a s).Prime → a r < a s → r < s := by
  sorry

end OMA.S_oeis_a364364
