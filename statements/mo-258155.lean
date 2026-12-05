import Mathlib

/-!
# A question about the golden ratio: signs of an inverse power series

Source: https://mathoverflow.net/questions/258155
Credit: @jarrettbranch

The question: *Suppose that c_0 + c_1x + c_2x^2 + ... = 1/(⌊r⌋ + ⌊2r⌋x + ⌊3r⌋x^2 + ...), where
r = (1+√5)/2. Let i_0 < i_1 < i_2 < ... be the numbers i for which c_i ≥ 0. Is i_j = 2j for every
j?* The asker lists `(c_0, c_1, c_2, ...) = (1, -3, 5, -9, 17, -30, 52, ...)` and restates the
question as: *do the signs alternate for the whole sequence?* (A second question asks for other
values of `r`; it is not stated here.)

Conventions:
* `f k = ⌊(k+1) r⌋`, so `f 0 = ⌊r⌋ = 1` and the series `∑ f k x^k` is invertible over `ℤ`. Its
  inverse has coefficients `c 0 = 1` and `c n = -∑_{k<n} f (n-k) c k` for `n ≥ 1`.
* `i_j = 2j` for every `j` says exactly that `c_i ≥ 0` iff `i` is even. `main` states this.
-/

namespace OMA.S_mo_258155

/-- `f k = ⌊(k+1) φ⌋` with `φ` the golden ratio. -/
noncomputable def f (k : ℕ) : ℤ := ⌊((k : ℝ) + 1) * Real.goldenRatio⌋

/-- The coefficients of `1 / ∑ f k x^k`. -/
noncomputable def c : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), f (n + 1 - k) * c k

/-- The first question of mo-258155, in the affirmative: `c_i ≥ 0` exactly for even `i`. -/
theorem main : ∀ i : ℕ, 0 ≤ c i ↔ Even i := by
  sorry

end OMA.S_mo_258155
