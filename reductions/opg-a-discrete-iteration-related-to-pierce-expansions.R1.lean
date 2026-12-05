import OMAStatements.S_opg_a_discrete_iteration_related_to_pierce_expansions

/-!
# A discrete iteration related to Pierce expansions: an integer core with binary logarithms

The target bound `P(a, b) ≤ C (log a)^2` uses the natural logarithm and a real constant. `H2` is
the integer core: a natural `C` with `P(a, b) ≤ C (log₂ a)^2` for `a > b > 0`, where
`log₂ = Nat.log 2`. `H1` is the bridge: `2^(log₂ a) ≤ a` and `log 2 > 1/2` give
`log₂ a ≤ 2 log a`, so `c = 4C` works.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1

open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions

/-- Bridge: the binary-logarithm integer bound gives the real `(log a)^2` bound. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ a b : ℕ, 0 < b → b < a → pierceLength a b ≤ C * Nat.log 2 a ^ 2) →
    ∃ C : ℝ, ∀ a b : ℕ, 0 < b → b < a →
      (pierceLength a b : ℝ) ≤ C * Real.log a ^ 2

/-- Integer core: `P(a, b) ≤ C (log₂ a)^2` for `a > b > 0`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 0 < b → b < a → pierceLength a b ≤ C * Nat.log 2 a ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1
