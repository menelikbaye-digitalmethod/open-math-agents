import Mathlib

/-!
# The inverse of the digamma function

Source: https://mathoverflow.net/questions/279575
Credit: @bry789123-star

The post starts from the fact that the digamma function has a unique zero `x₀` on the positive
half line and that the Gamma function is increasing on `(x₀, ∞)`. That fact is stated here, with
the digamma function taken in its standard definition (the post does not define it) as the
logarithmic derivative `ψ = Γ' / Γ` of the real Gamma function; "increasing" is stated in the
strict sense. This is class B: the post's actual question (a Pick-function extension of the
inverse of digamma or polygamma) is not what is stated here.
-/

namespace OMA.S_mo_279575

/-- The (real) digamma function, the logarithmic derivative `Γ' / Γ` of the Gamma function. -/
noncomputable def digamma (x : ℝ) : ℝ := logDeriv Real.Gamma x

theorem main : ∃ x₀ : ℝ, 0 < x₀ ∧ digamma x₀ = 0 ∧
    (∀ y : ℝ, 0 < y → digamma y = 0 → y = x₀) ∧ StrictMonoOn Real.Gamma (Set.Ioi x₀) := by
  sorry

end OMA.S_mo_279575
