import FormalConjectures.ErdosProblems.«872»

/-!
# Erdős Problem 872 (i): an integer core for a linear lower bound on the game length

`L(n)` is the length of the primitive-set game on `{2, …, n}` under optimal play. The target is
`L(n) ≥ ε n` eventually, for some real `ε > 0`. `H2` is the integer core: a natural `k > 0` with
`n ≤ k · L(n)` for all large `n`. `H1` is the bridge: take `ε = 1/k`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos872_erdos_872_parts_i_R2

open Filter

/-- Bridge: `n ≤ k L(n)` eventually, for a natural `k > 0`, gives `L(n) ≥ n/k`. -/
def H1 : Prop :=
  (∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, n ≤ k * Erdos872.L n) →
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (Erdos872.L n : ℝ) ≥ ε * n

/-- Integer core: some natural `k > 0` with `n ≤ k · L(n)` for all large `n`. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, n ≤ k * Erdos872.L n

theorem main : H1 → H2 → type_of% @Erdos872.erdos_872.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos872_erdos_872_parts_i_R2
