import Mathlib

/-!
# On almost perfect additive complements

Source: https://arxiv.org/abs/2610.35027 (Wouter van Doorn, Boning Liu, Quanyu Tang, 2026),
abstract.

Abstract of the source (excerpt): Let `A, B` be infinite sets of non-negative integers with
`n ∈ A + B` for all sufficiently large integers `n`. We prove that if `A(x)B(x) - x` does not tend
to infinity, then `limsup_{x → ∞} A(x)B(x)/x ∈ [3/2, 2]`. The lower bound is sharp, and confirms a
conjecture of Chen. [...] Motivated by the known spectrum of perfect additive complements, we
conjecture that the interval `(3/2, 8/5)` is also excluded for almost perfect additive
complements.

`main` states the lower bound `3/2` of the main theorem of the source (Chen's conjecture); the
upper bound `2` is not part of `main`.

Conventions:
* `A(x)` is the number of elements `a ∈ A` with `a ≤ x` (here `counting A x`). Since `0` is
  allowed in `A` and `B`, it is counted.
* `x` runs over the natural numbers, and the limsup is taken in `EReal`, so it exists also when it
  is infinite. At `x = 0` the quotient is `0` by Lean's convention, which does not affect a limsup.
-/

namespace OMA.S_arxiv_2610_35027

open Filter

/-- The counting function `A(x) = |{a ∈ A : a ≤ x}|`. -/
noncomputable def counting (A : Set ℕ) (x : ℕ) : ℕ :=
  (A ∩ Set.Iic x).ncard

/-- The source, lower bound: if `A + B` contains every large integer and `A(x)B(x) - x` does not
tend to infinity, then `limsup A(x)B(x)/x ≥ 3/2`. -/
theorem main : ∀ A B : Set ℕ, A.Infinite → B.Infinite →
    (∀ᶠ n : ℕ in atTop, ∃ a ∈ A, ∃ b ∈ B, a + b = n) →
    ¬ Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop →
    ((3 / 2 : ℝ) : EReal) ≤
      limsup (fun x : ℕ => ((counting A x * counting B x : ℝ) / (x : ℝ) : EReal)) atTop := by
  sorry

end OMA.S_arxiv_2610_35027
