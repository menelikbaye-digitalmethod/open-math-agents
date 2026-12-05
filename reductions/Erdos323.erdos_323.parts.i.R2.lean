import FormalConjectures.ErdosProblems.«323»

/-!
# Erdős Problem 323 (i): an integer core over exponents `1 - 1/j`

The target asks, for every `k ≥ 1` and real `ε > 0`, for `x^(1-ε) = O(f_{k,k}(x))` with real powers.
`H2` is the integer core: for every `k, j ≥ 1`, integers `C, N` with `x^j ≤ C^j f_{k,k}(x)^j x` for
`x ≥ N` (natural powers only). `H1` is the bridge: `(x^(1-1/j))^j x = x^j`, so `j`-th roots give
`x^(1-1/j) ≤ C f_{k,k}(x)`, and for `ε > 0` we pick `j` with `1/j ≤ ε`, so `x^(1-ε) ≤ x^(1-1/j)`
for `x ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos323_erdos_323_parts_i_R2

open Filter
open scoped Asymptotics

/-- Bridge: the integer bounds for every `j` give the real `ε` big-O statement. -/
def H1 : Prop :=
  (∀ k ≥ 1, ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      x ^ j ≤ C ^ j * Erdos323.f k k x ^ j * x) →
    ∀ k ≥ 1, ∀ ε > (0 : ℝ),
      (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (Erdos323.f k k x : ℝ))

/-- Integer core: `x^j ≤ C^j f_{k,k}(x)^j x` for large `x`, for every `k, j ≥ 1`. -/
def H2 : Prop :=
  ∀ k ≥ 1, ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ j ≤ C ^ j * Erdos323.f k k x ^ j * x

theorem main : H1 → H2 → type_of% @Erdos323.erdos_323.parts.i := fun h1 h2 => h1 h2

end OMA.R_Erdos323_erdos_323_parts_i_R2
