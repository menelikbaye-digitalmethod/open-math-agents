import Mathlib

/-!
# Surprisingly difficult limit of a sequence

Source: https://mathoverflow.net/questions/447592
Credit: @JeremyDevs

Question (MathOverflow 447592, 2023). Is there an easy way to prove that `|Re(a_n)| → ∞` where
`a_n = (1/2 + i √7/2)^n`? Of course `|a_n| → ∞`, but
`Re(a_n) = 2^{-n} ∑_{0 ≤ k ≤ [n/2]} (-1)^k binom(n, 2k) 7^k` is hard to estimate.

`main` states the claim `|Re(a_n)| → ∞` as `n → ∞`.

Conventions:
* `a_n` is computed in `ℂ` with `√7` the real square root `Real.sqrt 7`; the limit is
  `Filter.Tendsto … Filter.atTop Filter.atTop` over natural numbers `n`.
-/

namespace OMA.S_mo_447592

/-- `|Re((1/2 + i√7/2)^n)| → ∞` as `n → ∞`. -/
theorem main : Filter.Tendsto
    (fun n : ℕ => |((((1 : ℂ) / 2 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ) / 2) ^ n).re)|)
    Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_447592
