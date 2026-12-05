import Mathlib

/-!
# Summation of a series of floor functions

Source: https://mathoverflow.net/questions/48357
Credit: @JeremyDevs

Question (MathOverflow 48357). For an integer `N` and a small number `x` (for simplicity
`x = 2`), how can the sum `∑_{k=N}^{xN} ⌊N^2/k⌋` be computed faster than by adding its terms?

The answer reduces the number of terms by a factor of about `x` with the identity
`∑_{k=N}^{xN} ⌊N^2/k⌋ = ∑_{k=⌊N/x⌋+1}^{N} ⌊N^2/k⌋ + N - x N {N/x}`, where `{y}` is the
fractional part of `y` (a consequence of a lemma of Guersenzvaig and the answerer on sums of
quotients). `main` states this identity. (Whether an algorithm faster than `O(N)` exists, which
the answer leaves open, is not formalized.)

Conventions:
* `N ≥ 1` is a natural number and `x ≥ 1` a real number such that the upper limit `x N` is a
  natural number `M` (as it must be for the sum to make sense; `x = 2` is a special case).
* `⌊N^2/k⌋` is natural-number division `N^2 / k`; `⌊N/x⌋` is `Nat.floor`, and `{y}` is
  `Int.fract y`. Sums are over the integer intervals `Finset.Icc`; the identity is stated in `ℝ`.
-/

namespace OMA.S_mo_48357

/-- The floor-sum identity from the answer. -/
theorem main : ∀ (N : ℕ), 0 < N → ∀ (x : ℝ), 1 ≤ x → ∀ (M : ℕ), x * N = M →
    (∑ k ∈ Finset.Icc N M, ((N ^ 2 / k : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Icc (⌊(N : ℝ) / x⌋₊ + 1) N, ((N ^ 2 / k : ℕ) : ℝ)) + N -
        x * N * Int.fract ((N : ℝ) / x) := by
  sorry

end OMA.S_mo_48357
