import Mathlib

/-!
# OEIS A379748: rectangles containing exactly n square subarrays

Source: https://oeis.org/A379748
Credit: Sudharsan Rajendiran

A379748(n) (offset 1) is the number of ways to arrange unit square cells into an `i X j` rectangle
(an `i X j` and a `j X i` array being identical) which contains exactly `n` square subarrays of all
sizes. As the entry explains, an `m X k` array with `m ≥ k` contains
`S(m,k) = k(k+1)(3m-k+1)/6` squares, so `a(n)` is the number of solutions of `S(m,k) = n` with
`m ≥ k ≥ 1`. The entry records the conjecture that all natural numbers appear in the sequence; we
state that every positive integer is a value `a(n)` for some `n ≥ 1` (all terms are positive, since
the `n X 1` array always counts).

Conventions: `S(m,k) = n` is written as `6n = k(k+1)(3m-k+1)` (with `m ≥ k`, so the subtraction is
exact in `ℕ`); since `S(m,k) ≥ m`, all solutions have `m ≤ n`, so the search box `[1, n]^2` is
complete.
-/

namespace OMA.S_oeis_a379748

/-- A379748(n): the number of pairs `m ≥ k ≥ 1` with `k(k+1)(3m-k+1)/6 = n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p =>
    p.2 ≤ p.1 ∧ 6 * n = p.2 * (p.2 + 1) * (3 * p.1 - p.2 + 1)).card

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a379748
