import Mathlib

/-!
# Is this real sequence decreasing to 0?

Source: https://mathoverflow.net/questions/444826
Credit: @JeremyDevs

Question (MathOverflow 444826, 2023). Let `t > 0`, and for `k = 0, 1, 2, ...` let `b_k = k^t`,
`a_k = (b_k + b_{k+1})/2`, and set `A(n,t) = ∏_{k=0}^{n-1} (b_n - a_k)/(b_n - b_k)`. How does one
prove (or disprove) that for any fixed `t > 0`, `A(n,t)` is decreasing and approaches `0` as
`n → ∞`? (True for `t = 1`, where `A(n,1) = binom(2n-1, n-1) / 2^(2n-1)`; numerics suggest it
holds for all `t > 0`.)

`main` states that the claim holds for every `t > 0`.

Conventions:
* `k^t` is the real power `(k : ℝ) ^ t` (`Real.rpow`), with `0^t = 0` for `t > 0`.
* "Decreasing" is stated as `A (n+1) t < A n t` for all `n ≥ 1` (the sequence of the source
  starts at `n = 1`, and it is strictly decreasing in the known case `t = 1`).
-/

namespace OMA.S_mo_444826

/-- `A(n,t) = ∏_{k<n} (n^t - (k^t + (k+1)^t)/2) / (n^t - k^t)`. -/
noncomputable def A (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n,
    ((n : ℝ) ^ t - ((k : ℝ) ^ t + ((k : ℝ) + 1) ^ t) / 2) / ((n : ℝ) ^ t - (k : ℝ) ^ t)

/-- For every `t > 0` the sequence `A(n,t)` is decreasing and tends to `0`. -/
theorem main : ∀ t : ℝ, 0 < t → (∀ n : ℕ, 1 ≤ n → A (n + 1) t < A n t) ∧
    Filter.Tendsto (fun n : ℕ => A n t) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_444826
