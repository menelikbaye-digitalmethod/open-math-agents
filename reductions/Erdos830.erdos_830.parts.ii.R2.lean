import FormalConjectures.ErdosProblems.«830»

/-!
# Erdős Problem 830(ii): an integer core for `A(x) > x^{1 - o(1)}`

`A(x)` counts amicable pairs `1 ≤ a ≤ b ≤ x`. The target asks for a real `o(x) → 0` with
`x^{1 - o(x)} < A(x)` for large `x`. `H2` is the integer core: for every `j ≥ 1`,
`x^(j-1) ≤ A(x)^j` for all large natural `x` (natural powers, `A` as a `Finset` count).
`H1` is the bridge: with `o(x) = 1 - log A(x) / log x + 1/x`, `x^{1-o(x)} = A(x) e^{-log x / x} < A(x)`;
`A(x) ≤ x` (an amicable `a` determines `b = σ(a) - a`) gives `o ≥ 1/x`, and the core gives
`o(x) ≤ 1/j + log 2 / log x + 1/x`, so `o → 0`.
-/

-- Credit: @dogaozden

open Filter Asymptotics
open scoped ArithmeticFunction.sigma Classical

namespace OMA.R_Erdos830_erdos_830_parts_ii_R2

/-- Bridge: the integer power bound gives `x^{1 - o(x)} < A(x)` with `o = o(1)`. -/
def H1 : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      x ^ (j - 1) ≤ ((Finset.Icc 1 x ×ˢ Finset.Icc 1 x).filter
        fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card ^ j) →
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop, x ^ (1 - o x) < Erdos830.A x

/-- Integer core: for every `j ≥ 1`, `x^(j-1) ≤ A(x)^j` for all large natural `x`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    x ^ (j - 1) ≤ ((Finset.Icc 1 x ×ˢ Finset.Icc 1 x).filter
      fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card ^ j

theorem main : H1 → H2 → type_of% @Erdos830.erdos_830.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos830_erdos_830_parts_ii_R2
