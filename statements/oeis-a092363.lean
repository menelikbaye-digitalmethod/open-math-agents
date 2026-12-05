import Mathlib

namespace OMA.S_oeis_a092363

/-- Distance from the positive real k-th root of n to the nearest integer. -/
noncomputable def rootDistance (n k : ℕ) : ℝ :=
  let x := (n : ℝ) ^ (1 / (k : ℝ))
  min (x - (⌊x⌋ : ℤ)) ((⌈x⌉ : ℤ) - x)

def givesSequence (a : ℕ → ℕ) : Prop :=
  ∀ n ≥ 2, 2 ≤ a n ∧ a n ≤ n ∧
    ∀ k, 2 ≤ k → k ≤ n →
      rootDistance n (a n) ≤ rootDistance n k ∧
      (rootDistance n k = rootDistance n (a n) → a n ≤ k)

/-- The conjectured asymptotic behavior of the least minimizing exponent
in A092363, which starts at n = 2. -/
theorem main : ∃ a : ℕ → ℕ, givesSequence a ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a092363
