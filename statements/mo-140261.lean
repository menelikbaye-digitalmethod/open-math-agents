import Mathlib

/-!
# Integer-valued power towers

Source: https://mathoverflow.net/questions/140261
Credit: @JeremyDevs

Question (MathOverflow 140261, 2013). Let `f_n(a) = 2^{2^{⋰^{2^a}}}` with `n` 2s. Obviously
`f_n(a)` is an integer for every positive integer `n` and non-negative integer `a`. Are there any
positive integer `n` and negative integer `a` such that `f_n(a)` is an integer?

`main` states that there are none.

Conventions:
* `f 0 a = a` and `f (n+1) a = 2 ^ (f n a)` with real exponentiation, so `f n a` is the tower
  with `n` twos topped by `a`.
-/

namespace OMA.S_mo_140261

/-- The power tower with `n` twos and top exponent `a`. -/
noncomputable def f : ℕ → ℝ → ℝ
  | 0, a => a
  | n + 1, a => (2 : ℝ) ^ (f n a)

/-- No power tower of `n ≥ 1` twos topped by a negative integer is an integer. -/
theorem main : ∀ (n : ℕ) (a : ℤ), 0 < n → a < 0 → ¬ ∃ m : ℤ, f n (a : ℝ) = (m : ℝ) := by
  sorry

end OMA.S_mo_140261
