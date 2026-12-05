import Mathlib

/-!
# OEIS A356850: coprime to the previous Omega(a(n)) terms

Source: https://oeis.org/A356850
Credit: Sudharsan Rajendiran

A356850 is defined by `a(1) = 1`, `a(2) = 2` and, for `n > 2`, `a(n)` is the smallest positive number
not occurring earlier such that `a(n)` is coprime to the previous `Omega(a(n))` terms, where
`Omega(k)` is the number of prime factors of `k` counted with multiplicity. Scott R. Shannon (Aug 2022)
states the conjecture that the sequence is a permutation of the positive integers; we state that
conjecture.

Conventions: `Omega k` is the length of `Nat.primeFactorsList k`. The terms are built as a list,
newest first, starting from `[2, 1]`, so the previous `w` terms are `l.take w`. `a 0` is a placeholder
outside the offset, and the permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a356850

/-- `Omega k`: the number of prime factors of `k`, with multiplicity. -/
def Omega (k : ℕ) : ℕ := (Nat.primeFactorsList k).length

/-- The next term given the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ∀ x ∈ l.take (Omega m), Nat.Coprime m x}

/-- `terms k` = `[a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A356850(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a356850
