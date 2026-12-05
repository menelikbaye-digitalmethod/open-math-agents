import Mathlib

/-!
# The L¹ mean of the exponential sum over primes (Vaughan)

Source: https://mathoverflow.net/questions/473805
Credit: Sudharsan Rajendiran

Vaughan (Bull. London Math. Soc. 20 (1988)) proved
  √x ≪ ∫₀¹ |∑_{n ≤ x} Λ(n) e(αn)| dα ≪ √(x log x)
and said that the integral is likely to be ≍ √(x log x). The question recalls this; we state the
conjectured order of magnitude: there are constants 0 < c ≤ C and N₀ such that for all N ≥ N₀,
  c √(N log N) ≤ ∫₀¹ |∑_{n=1}^{N} Λ(n) e(nα)| dα ≤ C √(N log N).
(The upper bound is Vaughan's theorem; the open part is the lower bound.)

Formalization conventions: Λ is `ArithmeticFunction.vonMangoldt`, e(t) = exp(2πit), and the
parameter x is restricted to integers N (the sum depends only on ⌊x⌋, and √(x log x) changes by a
factor tending to 1 when x is replaced by ⌊x⌋).
-/

namespace OMA.S_mo_473805

/-- The L¹ mean over [0,1] of the exponential sum ∑_{n ≤ N} Λ(n) e(nα). -/
noncomputable def L1Mean (N : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1,
    ‖∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))‖

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * Real.sqrt (N * Real.log N) ≤ L1Mean N ∧
        L1Mean N ≤ C * Real.sqrt (N * Real.log N) := by
  sorry

end OMA.S_mo_473805
