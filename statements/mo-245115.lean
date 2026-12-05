import Mathlib

/-!
# Mersenne numbers with small Carmichael function

Source: https://mathoverflow.net/questions/245115
Credit: @jarrettbranch

The question: *Let λ(·) be the Carmichael function ... Can we prove that λ(2^n - 1) ≪ 2^{o(n)} for
infinitely many positive integers n?*

Conventions:
* `λ(m)` is the exponent of the unit group `(ℤ/mℤ)ˣ`, `Monoid.exponent (ZMod m)ˣ`.
* "`λ(2^n-1) ≪ 2^{o(n)}` for infinitely many `n`" means: for every `ε > 0` there are infinitely
  many `n` with `λ(2^n - 1) ≤ 2^{εn}`. (A constant factor can be absorbed by lowering `ε` slightly,
  since `n` is unbounded.) `main` states this in the affirmative.
-/

namespace OMA.S_mo_245115

/-- The Carmichael function `λ(m)`. -/
noncomputable def carmichael (m : ℕ) : ℕ := Monoid.exponent (ZMod m)ˣ

/-- The question of mo-245115, in the affirmative: for every `ε > 0`, `λ(2^n - 1) ≤ 2^{εn}` for
infinitely many `n`. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    (carmichael (2 ^ n - 1) : ℝ) ≤ (2 : ℝ) ^ (ε * n) := by
  sorry

end OMA.S_mo_245115
