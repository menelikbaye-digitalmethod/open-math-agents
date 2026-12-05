import Mathlib

/-!
# OEIS A084162: Record gaps between primes that are sums of two squares

Source: https://oeis.org/A084162
Credit: Sudharsan Rajendiran

A084162 (offset 0) gives the lengths of the record gaps between consecutive primes of the form
`x^2 + y^2` (A002313: `2` and the primes `≡ 1 (mod 4)`), i.e. the first-occurrence maximal gaps;
A084161 lists the primes starting these gaps and A268963 the primes ending them. Data:
`3, 8, 12, 16, 24, 32, ...`. Alexei Kourbatov conjectures:
(1) `a(n) < phi(4) * log^2(A268963(n))`, with `phi(4) = 2`;
(2) `a(n) < phi(4) * n^2` for all `n > 2` (Aug 2017; offset 0).
We state both as a conjunction.

Conventions: `q i` (0-indexed) is the `i`-th prime that is `2` or `≡ 1 (mod 4)`, via `Nat.nth`;
`g i = q (i+1) - q i` is the `i`-th gap; `i` is a record position if `g j < g i` for all `j < i`;
`idx n` is the `n`-th record position (0-indexed), `a n = g (idx n)` and the end-of-gap prime is
`q (idx n + 1)`. `log` is the natural logarithm `Real.log`.
-/

namespace OMA.S_oeis_a084162

/-- The `i`-th prime of the form `x^2 + y^2` (0-indexed): `2, 5, 13, 17, 29, ...`. -/
noncomputable def q (i : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ (p = 2 ∨ p % 4 = 1)) i

/-- The `i`-th gap. -/
noncomputable def g (i : ℕ) : ℕ := q (i + 1) - q i

/-- `i` is the position of a record gap. -/
def IsRec (i : ℕ) : Prop := ∀ j : ℕ, j < i → g j < g i

/-- The `n`-th record position. -/
noncomputable def idx (n : ℕ) : ℕ := Nat.nth IsRec n

/-- A084162(n). -/
noncomputable def a (n : ℕ) : ℕ := g (idx n)

/-- A268963(n), the prime at the end of the `n`-th record gap. -/
noncomputable def endPrime (n : ℕ) : ℕ := q (idx n + 1)

theorem main : (∀ n : ℕ, (a n : ℝ) < 2 * Real.log (endPrime n) ^ 2) ∧
    ∀ n : ℕ, 2 < n → a n < 2 * n ^ 2 := by
  sorry

end OMA.S_oeis_a084162
