import FormalConjectures.ErdosProblems.«1073»

/-!
# Erdős Problem 1073: an integer core for `A(x) ≤ x^{o(1)}`

`A(x)` counts composite `u < x` dividing some `n! + 1`. The target asks for a real error term
`o(x) → 0` with `A(x) ≤ x^{o(x)}` for every `x`. `H2` is the integer core: for every `j ≥ 1`,
`A(x)^j ≤ x` for all large `x` (natural powers only, `A(x)` as a `Finset` count).
`H1` is the bridge: take `o(x) = log A(x) / log x` (and `0` when `A(x) = 0` or `x < 2`), so
`x^{o(x)} = A(x)`, and `A(x)^j ≤ x` gives `0 ≤ o(x) ≤ 1/j`, i.e. `o → 0`.
-/

-- Credit: @dogaozden

open Nat Filter Asymptotics
open scoped Classical

namespace OMA.R_Erdos1073_erdos_1073_R2

/-- Bridge: the integer power bound gives `A(x) ≤ x^{o(x)}` with `o = o(1)`. -/
def H1 : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      ((Finset.range x).filter (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])).card ^ j ≤ x) →
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x, Erdos1073.A x ≤ x ^ (o x)

/-- Integer core: for every `j ≥ 1`, `A(x)^j ≤ x` for all large `x`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ((Finset.range x).filter (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])).card ^ j ≤ x

theorem main : H1 → H2 → type_of% @Erdos1073.erdos_1073 := fun h1 h2 => h1 h2

end OMA.R_Erdos1073_erdos_1073_R2
