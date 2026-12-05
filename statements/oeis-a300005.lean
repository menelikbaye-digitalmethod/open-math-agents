import Mathlib

/-!
# OEIS A300005: First occurrence of 2n among gaps of numbers avoiding F(k) mod F(k+1)

Source: https://oeis.org/A300005
Credit: Sudharsan Rajendiran

A300005(n) is the index of the first occurrence of `2n` in A300004 (or -1 if `2n` does not occur),
where A300004 are the first differences of the list A292794 of numbers not congruent to `F(k)`
modulo `F(k+1)` for any `k > 1` (`F` = Fibonacci numbers A000045). The entry states that it is
only conjectured that every even number occurs in A300004, i.e. that A300005(n) is never -1. We
state this conjecture: for every `n ≥ 1` there are consecutive terms of A292794 differing by `2n`.

Conventions: `Nat.fib` is A000045 (`fib 1 = fib 2 = 1`, `fib 3 = 2`). For `k ≥ 2` we have
`0 < F(k) < F(k+1)`, so `m ≡ F(k) (mod F(k+1))` is `m % F(k+1) = F(k)`. A292794 is listed in
increasing order, 0-indexed: `b i = Nat.nth Good i` (data 0, 4, 6, 10, 12, ...), and A300004(i) is
`b (i + 1) - b i`.
-/

namespace OMA.S_oeis_a300005

/-- `m` is in A292794: `m` is not congruent to `F(k)` modulo `F(k+1)` for any `k > 1`. -/
def Good (m : ℕ) : Prop := ∀ k : ℕ, 2 ≤ k → m % Nat.fib (k + 1) ≠ Nat.fib k

/-- A292794(i), 0-indexed. -/
noncomputable def b (i : ℕ) : ℕ := Nat.nth Good i

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, b (i + 1) = b i + 2 * n := by
  sorry

end OMA.S_oeis_a300005
