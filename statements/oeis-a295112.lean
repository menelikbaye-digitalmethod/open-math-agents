import Mathlib

/-!
# A295112: ratio and root-ratio conjectures

Source: https://oeis.org/A295112
Credit: @stoyanov-x

OEIS A295112 defines
`a(n) = sum_(k=0)^n C(n,2k) C(2k,k) / (2k-1)`.
The entry records Zhi-Wei Sun's conjecture that the sequence
`a(n+1)/a(n)` is strictly increasing for `n ≥ 5` and tends to `3`, while
`a(n+1)^(1/(n+1)) / a(n)^(1/n)` is strictly decreasing for `n ≥ 9` and tends
to `1`.

Terms beyond `n/2` in the finite sum have `C(n,2k) = 0`.  The ratio and
root-ratio sequences are cast to `ℝ`; the nonnegative integer bases make the
real powers unambiguous.
-/

namespace OMA.S_oeis_a295112

open Filter

/-- The rational sequence of OEIS A295112. -/
noncomputable def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) / (2 * (k : ℚ) - 1)

/-- The consecutive-term ratio `a(n+1)/a(n)`. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  (a (n + 1) : ℝ) / (a n : ℝ)

/-- The consecutive-term `n`-th-root ratio. -/
noncomputable def rootRatio (n : ℕ) : ℝ :=
  (a (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) /
    (a n : ℝ) ^ (1 / (n : ℝ))

/-- The two monotonicity and limit assertions recorded in OEIS A295112. -/
theorem main :
    StrictMonoOn ratio (Set.Ici 5) ∧
    Tendsto ratio atTop (nhds 3) ∧
    StrictAntiOn rootRatio (Set.Ici 9) ∧
    Tendsto rootRatio atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a295112
