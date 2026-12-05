import Mathlib

/-!
# A279609: a(n) = floor(H(k) + exp(H(k))*log(H(k))) - sigma(k) where H(k) is the k-th harmonic number Sum_{j=1..k} 1/j and k is the n-th colo

Source: https://oeis.org/A279609
Credit: @rantech-za

A279609 lists `F(k) = floor(H(k) + exp(H(k)) * log(H(k))) - sigma(k)` for `k` running through the
colossally abundant numbers A004490 (`2, 6, 12, 60, 120, 360, 2520, ...`), where `H(k)` is the
`k`-th harmonic number. By Lagarias's theorem, the Riemann hypothesis is equivalent to this
sequence never being negative. The entry states that by inspection the sequence appears to be
monotone increasing (a conjecture that would imply the Riemann hypothesis). Its first terms are
`0, 0, 0, 2, 6, 34, ...`, so monotone increasing means non-decreasing. We state: whenever
`m < n` are colossally abundant, `F(m) ≤ F(n)`, which is the same as the sequence being
non-decreasing along the increasing enumeration of A004490.

Conventions: following A004490, `m` is colossally abundant if `m > 1` and there is a real
`ε > 0` with `σ(m) / m^(1+ε) ≥ σ(k) / k^(1+ε)` for all `k > 1` (`σ` = `ArithmeticFunction.sigma 1`,
real powers `Real.rpow`). `H(k)` is Mathlib's `harmonic k = ∑ j ∈ [1, k], 1/j`, `exp` and `log`
are the real exponential and natural logarithm, and the floor is the integer floor.

The entry also mentions, only as an example of easy stronger conjectures, that `F(n)/2^n`
appears monotone increasing; that example is deliberately not stated here.

Check: a high-precision computation (mpmath, 80 digits) of `F` at the first 22 terms of
A004490 matches the first 13 of the 22 listed terms, `0, 0, 0, 2, 6, 34, 207, 492, 9051, 143828,
306310, 963859, 5155084`, exactly (through `k = 21621600`). From `k = 367567200` on, the listed
terms are slightly smaller than the exact values (`81053635` against `81053642`, `1334916490`
against `1334916535`, and so on), apparently from a limited-precision evaluation in the original
computation; both the listed and the exact values are non-decreasing. The statement uses the
exact definition from the name.
-/

namespace OMA.S_oeis_a279609

/-- `m` is a colossally abundant number (A004490). -/
def IsCA (m : ℕ) : Prop :=
  1 < m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
    (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
      (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε)

/-- `F k = floor(H(k) + exp(H(k)) * log(H(k))) - sigma(k)`, the term of A279609 at `k`. -/
noncomputable def F (k : ℕ) : ℤ :=
  ⌊((harmonic k : ℚ) : ℝ) + Real.exp ((harmonic k : ℚ) : ℝ) * Real.log ((harmonic k : ℚ) : ℝ)⌋ -
    (ArithmeticFunction.sigma 1 k : ℤ)

/-- Conjecture: A279609 is monotone (non-decreasing) along the colossally abundant numbers. -/
theorem main : ∀ m n : ℕ, IsCA m → IsCA n → m < n → F m ≤ F n := by
  sorry

end OMA.S_oeis_a279609
