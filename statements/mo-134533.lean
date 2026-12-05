import Mathlib

/-!
# Is OEIS A002387 equal to round(e^(n - γ))?

Source: https://mathoverflow.net/questions/134533
Credit: @jarrettbranch

The question: *Based on the comments on OEIS-A002387: a_n = 1, 2, 4, 11, 31, 83, 227, 616, ... it
is likely, that the sequence a_n coincides with [e^(n-γ)], where γ is the Euler-Mascheroni constant
and [·] is the rounding function (remark made by Dean Hickerson). Is there a formal proof, that
OEIS-A002387 is [e^(n-γ)]?*

Conventions:
* A002387 is the least `k` such that the harmonic number `H_k = 1 + 1/2 + ... + 1/k` exceeds `n`
  (offset 0): `a_0 = 1, a_1 = 2, a_2 = 4, a_3 = 11, ...`. The harmonic numbers are unbounded, so
  `sInf` is the actual minimum.
* `γ` is `Real.eulerMascheroniConstant`, and the rounding function is `round : ℝ → ℤ`.
* `main` states the identity asked about, for every `n ≥ 0`.
-/

namespace OMA.S_mo_134533

/-- A002387: the least `k` with `H_k > n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | (n : ℝ) < ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i}

/-- The identity asked about in mo-134533: `A002387(n) = round(e^(n - γ))` for all `n`. -/
theorem main : ∀ n : ℕ, (a n : ℤ) = round (Real.exp ((n : ℝ) - Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_mo_134533
