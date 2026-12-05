import Mathlib

/-!
# MathOverflow 353411: Discrete superharmonicity

Source: https://mathoverflow.net/questions/353411
Credit: @YevhenDiachenko0

The discrete Laplace operator of `f : ℤ × ℤ → ℝ` is
`Δf(n, m) = (f(n+1, m) + f(n, m+1) + f(n-1, m) + f(n, m-1)) / 4 - f(n, m)`.
Question 1 asks whether upper-bounded discrete harmonic functions (`Δf = 0`) on `ℤ × ℤ` are constant
(the asker has proved this); Question 2 asks whether this is still true for discrete subharmonic
functions (`Δf ≥ 0`, as in the post).  We state Question 2: every `f` with `Δf ≥ 0` everywhere that is
bounded above is constant.  Question 1 is the special case `Δf = 0`.
-/

namespace OMA.S_mo_353411

theorem main : ∀ f : ℤ × ℤ → ℝ,
    (∀ n m : ℤ, 0 ≤ (f (n + 1, m) + f (n, m + 1) + f (n - 1, m) + f (n, m - 1)) / 4 - f (n, m)) →
    (∃ C : ℝ, ∀ p, f p ≤ C) →
    ∃ c : ℝ, ∀ p, f p = c := by
  sorry

end OMA.S_mo_353411
