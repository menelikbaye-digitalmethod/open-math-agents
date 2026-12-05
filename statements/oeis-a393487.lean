import Mathlib

/-!
Source: OEIS A393487, Morten Brydensholt, with the hard-rod convention of A394326
and the diagonal coefficient convention of A393486. The variables n and j
satisfy 0 ≤ j ≤ n. Multiplying the diagonal formula by 2^(2*j) removes negative
exponents without changing its values. The existence quantifier gives meaning
to the two triangles using the source's eventual polynomial and diagonal
identities; the coefficients in these binomial bases are unique on their
respective triangles.
-/

namespace OMA.S_oeis_a393487

open scoped BigOperators Polynomial PowerSeries

/-- Deficit polynomial for prefixes of three-row Young words with this row count.
Each summand removes the final row letter, then restores its deficit. -/
noncomputable def prefixCounts : ℕ → ℕ → ℕ → ℕ → ℤ[X]
  | 0, a, b, c => if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0
  | k + 1, a, b, c =>
    if c ≤ b ∧ b ≤ a then
      (if b < a then Polynomial.X ^ (2 * (a - 1) - b - c) * prefixCounts k (a - 1) b c else 0) +
      (if c < b then Polynomial.X ^ (b - 1 - c) * prefixCounts k a (b - 1) c else 0) +
      (if 0 < c then prefixCounts k a b (c - 1) else 0)
    else 0

/-- The hard-rod series uses the row word of rectangular width s+1 at index s. -/
noncomputable def rowWordSeries : PowerSeries (ℤ[X]) :=
  PowerSeries.mk fun s => prefixCounts (3 * (s + 1)) (s + 1) (s + 1) (s + 1)

/-- The hard-rod identity is Z = 1 / (1 - x - C). The constant coefficient of Z is 1. -/
noncomputable def clusterSeries : PowerSeries (ℤ[X]) :=
  1 - PowerSeries.X - PowerSeries.invOfUnit rowWordSeries 1

noncomputable def excessCount (s n : ℕ) : ℤ :=
  (PowerSeries.coeff s clusterSeries).coeff (3 * s - 2 + n)

def IsTailTriangle (T : ℕ → ℕ → ℤ) : Prop :=
  ∀ n, ∃ s₀ : ℕ, ∀ s, max 2 s₀ ≤ s →
    excessCount s n = ∑ k ∈ Finset.range (n + 1), T n k * ((s - 2).choose k : ℤ)

def IsDiagonalTriangle (T U : ℕ → ℕ → ℤ) : Prop :=
  ∀ n j : ℕ, j ≤ n → (2 : ℤ) ^ (2 * j) * T n (n - j) =
    (2 : ℤ) ^ n * (∑ r ∈ Finset.range (j + 1), U j r * (n.choose r : ℤ))

theorem main :
    ∃ T U : ℕ → ℕ → ℤ, IsTailTriangle T ∧ IsDiagonalTriangle T U ∧
      (∀ j, U j j = (3 : ℤ) ^ j) ∧ (∀ n, T n n = (2 : ℤ) ^ n) := by
  sorry

end OMA.S_oeis_a393487
