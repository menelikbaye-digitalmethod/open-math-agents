import Mathlib

/-!
# About the integral ∫₀¹ log(x)/√(1+x⁴) dx and elliptic functions

Source: https://mathoverflow.net/questions/392589
Credit: @bry789123-star

The post states the evaluation
  ∫₀¹ log(x)/√(1+x⁴) dx = -₃F₂(1/4, 1/4, 1/2; 5/4, 5/4; -1)
as its starting point (its equation (1)). This identity is what is stated here.
The post's actual question (whether the integral has a closed form via elliptic
functions) is not what is stated.

`hyp3F2` is the standard generalized hypergeometric series (not defined in the post):
₃F₂(a₁,a₂,a₃; b₁,b₂; z) = Σₙ (a₁)ₙ(a₂)ₙ(a₃)ₙ / ((b₁)ₙ(b₂)ₙ n!) zⁿ, with (a)ₙ the
rising factorial (Pochhammer symbol). At the parameters used here the series
converges absolutely.
-/

namespace OMA.S_mo_392589

/-- The generalized hypergeometric series ₃F₂(a₁,a₂,a₃; b₁,b₂; z). -/
noncomputable def hyp3F2 (a₁ a₂ a₃ b₁ b₂ z : ℝ) : ℝ :=
  ∑' n : ℕ, (ascPochhammer ℝ n).eval a₁ * (ascPochhammer ℝ n).eval a₂ *
      (ascPochhammer ℝ n).eval a₃ /
    ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂ * (n.factorial : ℝ)) * z ^ n

theorem main :
    ∫ x in (0 : ℝ)..1, Real.log x / Real.sqrt (1 + x ^ 4) =
      -hyp3F2 (1 / 4) (1 / 4) (1 / 2) (5 / 4) (5 / 4) (-1) := by
  sorry

end OMA.S_mo_392589
