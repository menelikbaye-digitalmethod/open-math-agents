import Mathlib

/-!
# A076635: last non-positive term of a quadratic recurrence, and a growth law

Source: https://oeis.org/A076635
Credit: @prbuckley

For each n ≥ 1, let b(1) = 1/n, b(2) = 1, and b(k+1) = |b(k)| - b(k-1)².
The sequence a(n) is defined so that b(k) > 0 for all k > a(n); the example
n = 5 has b(11) < 0 and b(k) > 0 for every k > 11, hence a(5) = 11 (so a(n)
is the last index at which b is non-positive, assuming such a last index
exists).

A comment conjectures that, for each n, (b(k) - k) / log(k) tends to a
finite limit depending only on n. We state eventual positivity (so that
a(n) exists and is finite) together with that limit. Indices of `b` below
are 1-based, matching the entry (`b n 0` is unused).
-/

namespace OMA.S_oeis_a076635

open Filter
open scoped Topology

/-- The recurrence `b`, 1-based: `b n 1 = 1/n`, `b n 2 = 1`. -/
noncomputable def b (n k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => 1 / (n : ℝ)
  | 2 => 1
  | k + 1 => |b n k| - b n (k - 1) ^ 2

/-- Eventual positivity of `b`, and the conjectured logarithmic growth. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      (∃ A : ℕ, ∀ k, A < k → 0 < b n k) ∧
        ∃ L : ℝ, Tendsto (fun k : ℕ => (b n k - k) / Real.log k) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a076635
