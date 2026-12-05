import Mathlib

/-!
# OEIS A398786: number of times n appears in A091508

Source: https://oeis.org/A398786
Credit: Sudharsan Rajendiran

A091508(m) is the least `k` such that `b(k) = 1`, where `b(1) = m` and `b(k+1) = b(k) + k + 1` if
`gcd(k+1, b(k)) = 1`, or else `b(k)/gcd(k+1, b(k))`. A398786(n) (offset 1) is the number of times
`n` appears in A091508, i.e. the number of `m ≥ 1` with A091508(m) = n. The entry conjectures that
`a(n) ≥ Product_{k=2..n} (A000005(k) - 1)`, where A000005(k) is the number of divisors of `k`.
We state this for all `n ≥ 1`.

Conventions: `b m k` is `b(k)` for the start `m` (defined for `k ≥ 1`; the value at `k = 0` is
unused). `Hits m n` says A091508(m) = n: `b(n) = 1` and `b(k) ≠ 1` for `1 ≤ k < n`. Whether
A091508(m) exists for every `m` is itself an open conjecture, but it does not matter here: `a(n)`
counts the `m` with A091508(m) = n. This set is finite (the entry notes A091508(m) > n for
`m > n!`), and `a(n)` is its `Set.ncard`.
-/

namespace OMA.S_oeis_a398786

/-- One step: from `x = b(j-1)` to `b(j)`. -/
def step (j x : ℕ) : ℕ := if Nat.gcd j x = 1 then x + j else x / Nat.gcd j x

/-- `b m k` = `b(k)` with `b(1) = m`. -/
def b (m : ℕ) : ℕ → ℕ
  | 0 => m
  | 1 => m
  | k + 2 => step (k + 2) (b m (k + 1))

/-- A091508(m) = n. -/
def Hits (m n : ℕ) : Prop := b m n = 1 ∧ ∀ k, 1 ≤ k → k < n → b m k ≠ 1

/-- A398786(n): the number of `m ≥ 1` with A091508(m) = n. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {m : ℕ | 1 ≤ m ∧ Hits m n}

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∏ k ∈ Finset.Icc 2 n, (k.divisors.card - 1) ≤ a n := by
  sorry

end OMA.S_oeis_a398786
