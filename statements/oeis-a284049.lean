import Mathlib

/-!
# OEIS A284049: least unused positive integer whose sum with the previous term is a prime power

Source: https://oeis.org/A284049
Credit: Sudharsan Rajendiran

A284049 is defined by `a(1) = 1`, and for `n ≥ 2`, `a(n)` is the smallest positive integer not
already in the sequence such that `a(n) + a(n-1)` is a prime power (offset 1). The entry
(Ilya Gutkovskiy, Mar 19 2017) states the conjecture that the sequence is a permutation of the
natural numbers. We state that `a` is a bijection from the positive integers onto the positive
integers: it is injective on `n ≥ 1`, and every `k ≥ 1` equals some `a(n)` with `n ≥ 1`.

Conventions: prime power is Mathlib `IsPrimePow` (`p ^ k` with `p` prime and `k ≥ 1`); since all
sums involved are at least `3`, whether `1` counts as a prime power does not matter. `terms n` is
the list `[a(1), ..., a(n+1)]`, each new term being the least `m > 0` not in the list with the
required property (such `m` always exist, e.g. `m = 2 ^ j - last` for large `j`, so `sInf` is
the least one).
-/

namespace OMA.S_oeis_a284049

/-- The next term after the list `L` of previous terms: the least `m > 0` not in `L` such that
`m` plus the last term of `L` is a prime power. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ IsPrimePow (m + L.getLastD 0)}

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [next (terms n)]

/-- A284049(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- Conjecture: `a` is a permutation of the positive integers. -/
theorem main :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by
  sorry

end OMA.S_oeis_a284049
