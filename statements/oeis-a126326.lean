import Mathlib

/-!
# OEIS A126326: least number not a subset sum, subset product or power of earlier terms

Source: https://oeis.org/A126326
Credit: Sudharsan Rajendiran

A126326: a(1) = 1; for n > 1, a(n) is the smallest number which is not a sum or product or power
of any subset of the numbers a(1), ..., a(n-1). Colin Barker conjectured (Jun 21 2019) the g.f.
`x(1 - x)(1 + 3x + 6x^2 + 11x^3 + 10x^4 + 15x^5 + 6x^6 + 4x^7 + 10x^8 + 166x^10 + 52x^11
+ 236x^12 - 236x^13 - 210x^14) / (1 - 2x^2 - 4x^4 + 2x^6)` and the recurrence
`a(n) = 2a(n-2) + 4a(n-4) - 2a(n-6)` for `n > 16`. We state both, the g.f. as an identity of
formal power series over `ℚ` with the denominator multiplied across (offset 1, so the coefficient
of `x^0` is taken to be 0).

Conventions (chosen reading, as in the entry's example for a(4)): a positive integer `m` is
excluded if it is the sum of a nonempty subset of the earlier terms, the product of a nonempty
subset of the earlier terms, or a power `x^k` (`k ≥ 2`) of a single earlier term `x`. This reading
reproduces the first 25 listed terms (checked numerically; the reading where powers of subset products
are also excluded gives the same terms there).
-/

namespace OMA.S_oeis_a126326

/-- `m` is a nonempty subset sum, a nonempty subset product, or a power `x^k` (`k ≥ 2`) of an
element `x` of `L`. -/
def Covered (L : List ℕ) (m : ℕ) : Prop :=
  (∃ s ⊆ L.toFinset, s.Nonempty ∧ (∑ x ∈ s, x = m ∨ ∏ x ∈ s, x = m)) ∨
    ∃ x ∈ L, ∃ k : ℕ, 2 ≤ k ∧ x ^ k = m

/-- The smallest positive integer not covered by the list `L`. -/
noncomputable def next (L : List ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ ¬ Covered L m}

/-- `terms k` is the list `[a(1), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => terms k ++ [next (terms k)]

/-- A126326(n) for `n ≥ 1` (offset 1); the value at `n = 0` is a junk value. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (1 - 2 * X ^ 2 - 4 * X ^ 4 + 2 * X ^ 6) =
      X * (1 - X) * (1 + 3 * X + 6 * X ^ 2 + 11 * X ^ 3 + 10 * X ^ 4 + 15 * X ^ 5 + 6 * X ^ 6 +
        4 * X ^ 7 + 10 * X ^ 8 + 166 * X ^ 10 + 52 * X ^ 11 + 236 * X ^ 12 - 236 * X ^ 13 -
        210 * X ^ 14) ∧
    ∀ n : ℕ, 16 < n → (a n : ℤ) = 2 * a (n - 2) + 4 * a (n - 4) - 2 * a (n - 6) := by
  sorry

end OMA.S_oeis_a126326
