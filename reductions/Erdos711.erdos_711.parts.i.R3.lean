import FormalConjectures.ErdosProblems.«711»

/-!
# Erdős Problem 711(i): an integer core for `f(n, m) ≤ n^{1 + o(1)}`

The target asks for one real error `e(n) → 0` with, for all large `n` and every `m`, an interval
length `L ≤ n^{1 + e(n)}` admitting the divisible distinct tuple. `H2` is the integer core: for
every `j ≥ 1`, for all large `n` and every `m` there is such an `L` with `L^j ≤ n^(j+1)` (natural
powers only). `H1` is the bridge: a diagonal `K(n)` (the largest `j ≤ n` whose threshold is passed)
tends to infinity, and `e(n) = 1 / K(n)` works because `L^K ≤ n^(K+1)` gives `L ≤ n^{1 + 1/K}`.
-/

-- Credit: @dogaozden

open Filter Asymptotics

namespace OMA.R_Erdos711_erdos_711_parts_i_R3

/-- Bridge: the integer `j`-th power bounds for every `j` give `L ≤ n^{1 + o(1)}`. -/
def H1 : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,
      Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1)) →
    ∃ error : ℕ → ℝ, error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop, ∀ m, ∃ L,
      Erdos711.HasDivisibleDistinctTuple n m L ∧ (L : ℝ) ≤ Real.rpow n (1 + error n)

/-- Integer core: for every `j ≥ 1`, eventually every `m` has a valid `L` with `L^j ≤ n^(j+1)`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,
    Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1)

theorem main : H1 → H2 → type_of% @Erdos711.erdos_711.parts.i := fun h1 h2 => h1 h2

end OMA.R_Erdos711_erdos_711_parts_i_R3
