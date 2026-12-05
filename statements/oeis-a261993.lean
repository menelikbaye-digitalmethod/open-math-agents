import Mathlib

/-!
# OEIS A261993: distinct fractional parts of interval sums of 1/(p-1)

Source: https://oeis.org/A261993
Credit: Sudharsan Rajendiran

A261993(n) is the number of distinct fractional parts of the numbers
`1/(prime(j)-1) + ... + 1/(prime(k)-1)` with `1 ≤ j ≤ k ≤ n` (offset 1), where the fractional part of
`x` is `x - floor(x)`. Zhi-Wei Sun conjectured (Sep 2015) a statement about coincidences of such
fractional parts which, as the OEIS entry notes, implies `a(n) = n(n-1)/2 - 2` for all `n > 18`.
We state this consequence.

Conventions: `prime(i)` is `Nat.nth Nat.Prime (i - 1)` (so `prime(1) = 2`); the sums are computed in
`ℚ` and the fractional part is `Int.fract`.
-/

namespace OMA.S_oeis_a261993

/-- The `i`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- A261993(n): the number of distinct values of `Int.fract (∑_{i=j..k} 1/(prime i - 1))` over
`1 ≤ j ≤ k ≤ n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2)).image (fun p =>
    Int.fract (∑ i ∈ Finset.Icc p.1 p.2, (1 : ℚ) / ((prime i : ℚ) - 1)))).card

theorem main : ∀ n : ℕ, 18 < n → a n = n * (n - 1) / 2 - 2 := by
  sorry

end OMA.S_oeis_a261993
