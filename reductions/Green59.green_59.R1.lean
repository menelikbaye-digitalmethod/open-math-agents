import FormalConjectures.GreensOpenProblems.«59»

/-!
# Green's problem 59: an integer core over smoothness bounds `N^(1/j)`

The target quantifies over real `ε > 0` with the real smoothness bound `N^ε`. `H2` is the integer
core: for every `j ≥ 1`, eventually every `n ∈ [2, N]` is `a + b` with `a, b > 0` and every prime
factor `p` of `a` or `b` satisfying `p^j ≤ N` (natural powers only). `H1` is the bridge:
`p^j ≤ N` gives `p ≤ N^(1/j)`, and for `ε > 0` we pick `j` with `1/j ≤ ε`, so `N^(1/j) ≤ N^ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green59_green_59_R1

open Filter

/-- Bridge: the integer smoothness statements for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 2 N, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      a + b = n ∧ (∀ p ∈ a.primeFactors, p ^ j ≤ N) ∧ (∀ p ∈ b.primeFactors, p ^ j ≤ N)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 2 N, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      a + b = n ∧ Green59.IsSmooth ((N : ℝ) ^ ε) a ∧ Green59.IsSmooth ((N : ℝ) ^ ε) b

/-- Integer core: eventually every `n ∈ [2, N]` splits as `a + b` with all prime factors `p^j ≤ N`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 2 N, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    a + b = n ∧ (∀ p ∈ a.primeFactors, p ^ j ≤ N) ∧ (∀ p ∈ b.primeFactors, p ^ j ≤ N)

theorem main : H1 → H2 → type_of% @Green59.green_59 := fun h1 h2 => h1 h2

end OMA.R_Green59_green_59_R1
