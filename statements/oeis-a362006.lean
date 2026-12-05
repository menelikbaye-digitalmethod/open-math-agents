import Mathlib
/-
# A362006: partial sums of the exponential series and `floor(e^n)`

Source: https://oeis.org/A362006

The sequence `a(n)` is the least `m` such that the floor of the
partial sum `sum_{k=0}^{m} n^k / k!` equals the floor of `e^n`.  It is
conjectured that `a(n) <= 3n` for every `n`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that conjecture in the equivalent form that some `m` at
most `3n` already reaches the right floor.  An independent high
precision computation reproduced the published values for `n` up to
`49` and found no violation of the bound up to `n = 200`.  The body
remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a362006

/-- Conjecture: some partial sum of the exponential series up to degree
at most `3n` has the same floor as `e^n`. -/
theorem main :
    ∀ n : ℕ, ∃ m : ℕ, m ≤ 3 * n ∧
      ⌊Real.exp (n : ℝ)⌋ =
        ⌊∑ k ∈ Finset.range (m + 1),
          (n : ℝ) ^ k / (Nat.factorial k : ℝ)⌋ := by
  sorry

end OMA.S_oeis_a362006
