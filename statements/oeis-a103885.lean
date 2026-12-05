import Mathlib

/-!
# A103885: Recurrences for subsequences of the sequence

Source claim: For each fixed positive integer `m`, the sequence `b(n) := a(m*n)`, where
`a(n) = [x^(2*n)] ((1 + x)/(1 - x))^n`, satisfies the stated recurrence with polynomials
`P(2*m,n)` and `Q(2*m,n)` of degree `2*m`. Conjecturally, `P(2*m,n) = P(2*m,1-n)` and its
zeros lie in `[0,1]`; the zeros of `Q(2*m,n^2)` lie in `[-1,1]`.
Source: https://oeis.org/A103885
-- Credit: @max-otc
-/

namespace OMA.S_oeis_a103885

noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff (2 * n)
    (((1 + PowerSeries.X) * PowerSeries.mk 1 : PowerSeries ℤ) ^ n)

noncomputable def b (m n : ℕ) : ℤ := a (m * n)

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      ∃ P Q : Polynomial ℚ,
        P.natDegree = 2 * m ∧ Q.natDegree = 2 * m ∧
        (∀ n : ℕ, 1 ≤ n →
          (∏ k ∈ Finset.Icc 1 (2 * m), ((2 * m * n : ℚ) + k)) *
              P.eval (n : ℚ) * (b m (n + 1) : ℚ) +
            (-1 : ℚ) ^ m *
              (∏ k ∈ Finset.Icc 1 (2 * m), ((2 * m * n : ℚ) - k)) *
              P.eval (-(n : ℚ)) * (b m (n - 1) : ℚ) =
            Q.eval ((n : ℚ) ^ 2) * (b m n : ℚ)) ∧
        P = P.comp (1 - Polynomial.X) ∧
        (∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1) ∧
        (∀ z : ℂ, Polynomial.aeval (z ^ 2) Q = 0 → z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1) := by
  sorry

end OMA.S_oeis_a103885
