import Mathlib

/-!
# Are the `p`-adic digits of roots of unity equidistributed?

Source: https://mathoverflow.net/questions/416945
Credit: @petepp2

Let `α ∈ ℤ_p` be a root of unity with `α ≠ ±1`, and write `α = ∑ aₙ pⁿ` with digits
`aₙ ∈ {0, 1, …, p - 1}`. Is it true that the digits are equidistributed, i.e. for every
`b ∈ {0, …, p - 1}`, `#{n ≤ N : aₙ = b} / N → 1/p`? (Numerical experiments suggest so; it fails
for `α = ±1`.)

We state the positive answer. The digit `aₙ` is computed from the canonical approximation
`α.appr (n + 1) ∈ [0, p^{n+1})` of `α` modulo `p^{n+1}` as `⌊α.appr (n + 1) / pⁿ⌋`.
-/

namespace OMA.S_mo_416945

/-- The `n`-th `p`-adic digit of `x ∈ ℤ_p`. -/
noncomputable def digit (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) : ℕ := x.appr (n + 1) / p ^ n

/-- MathOverflow 416945: the `p`-adic digits of a root of unity `α ≠ ±1` in `ℤ_p` are
equidistributed. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (α : ℤ_[p]), (∃ k : ℕ, 0 < k ∧ α ^ k = 1) →
    α ≠ 1 → α ≠ -1 → ∀ b : ℕ, b < p →
      Filter.Tendsto
        (fun N : ℕ => (((Finset.range N).filter fun n => digit p α n = b).card : ℝ) / N)
        Filter.atTop (nhds (1 / p)) := by
  sorry

end OMA.S_mo_416945
