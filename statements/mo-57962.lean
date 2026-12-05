import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matrix normalization for constant row and column sums

Source: https://mathoverflow.net/questions/57962
Credit: @yhay81

The question multiplies the rows and columns of a matrix `M` with strictly positive entries by
real factors to get a matrix `N` whose row sums are all `1/m` and whose column sums are all
`1/n`. For `m = n = 2` and `M = (a, b; c, d)` it writes
`N = (λ α a, λ β b; μ α c, μ β d)` with all four sums equal to `0.5`. In a comment the asker
says that for strictly positive `2 × 2` matrices the upper left entry of `N` is
`1 / (2 (1 + √(bc/(da))))`, and that `N` is symmetric.

That `2 × 2` claim is stated here, with positive scaling factors: such factors exist, and for
every such choice the upper left entry of `N` is `1 / (2 (1 + √(bc/(da))))`, `N` is symmetric,
and its two diagonal entries are equal (so all of `N` is determined).

Not stated here: the general `m × n` case, for which the question asks a formula.
-/

namespace OMA.S_mo_57962

/-- The four row and column sums of `N = (λ α a, λ β b; μ α c, μ β d)` are all `1/2`. -/
def Balanced (a b c d l m α β : ℝ) : Prop :=
  l * α * a + l * β * b = 1 / 2 ∧ m * α * c + m * β * d = 1 / 2 ∧
    l * α * a + m * α * c = 1 / 2 ∧ l * β * b + m * β * d = 1 / 2

/-- For a strictly positive `2 × 2` matrix, positive scalings exist, and every one gives the
upper left entry `1 / (2 (1 + √(bc/(da))))`, a symmetric `N` and equal diagonal entries. -/
theorem main :
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      (∃ l m α β : ℝ, 0 < l ∧ 0 < m ∧ 0 < α ∧ 0 < β ∧ Balanced a b c d l m α β) ∧
      ∀ l m α β : ℝ, 0 < l → 0 < m → 0 < α → 0 < β → Balanced a b c d l m α β →
        l * α * a = 1 / (2 * (1 + Real.sqrt (b * c / (d * a)))) ∧
          l * β * b = m * α * c ∧ l * α * a = m * β * d := by
  sorry

end OMA.S_mo_57962
