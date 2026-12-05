import Mathlib

/-!
# Lower bounds for the period length of the continued fraction of `√d`

Source: https://mathoverflow.net/questions/23134

Question (MathOverflow 23134, 2010). The asker looked for a lower bound on the period length of
the simple continued fraction of `√d` (for non-square `d`) in terms of the size of `d`. As the
asker records in the edited question, no such lower bound tending to infinity is possible:
for every `n ≥ 1` the continued fraction of `√(n² + 1)` is `[n; 2n, 2n, 2n, …]`, whose period
has length `1` regardless of how large `n` is.

`main` states this: for every `n ≥ 1`, the continued fraction `GenContFract.of √(n² + 1)`
computed by Mathlib has integer part `n` and every partial denominator equal to `2n` (with all
partial numerators `1`).
-/

namespace OMA.S_mo_23134

/-- For every `n ≥ 1`, the simple continued fraction of `√(n² + 1)` is `[n; 2n, 2n, 2n, …]`,
so its period length is `1` for arbitrarily large `n² + 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (GenContFract.of (Real.sqrt ((n : ℝ) ^ 2 + 1))).h = n ∧
      ∀ k : ℕ, (GenContFract.of (Real.sqrt ((n : ℝ) ^ 2 + 1))).s.get? k =
        some ⟨1, 2 * (n : ℝ)⟩ := by
  sorry

end OMA.S_mo_23134
