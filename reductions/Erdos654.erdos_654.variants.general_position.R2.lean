import FormalConjectures.ErdosProblems.«654»

/-!
# Erdős Problem 654 (general position): an integer core with `c = 1/m`

The target asks for a real `c > 0` such that, for all large `n`, every `n`-point set in general
position has a point with more than `(1/3 + c) n` distinct distances. `H2` is the integer core with
`c = 1/m`: a natural `m ≥ 1` with `(m + 3) n < 3 m d(x)` (all natural). `H1` is the bridge:
`(1/3 + 1/m) n = (m + 3) n / (3 m)`, so the natural inequality divided by `3 m` gives the real one.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos654_erdos_654_variants_general_position_R2

open Filter Asymptotics Finset EuclideanGeometry

/-- Bridge: the integer bound `(m + 3) n < 3 m d(x)` gives `(1/3 + 1/m) n < d(x)`. -/
def H1 : Prop :=
  (∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
      ∃ x ∈ A, (m + 3) * n < 3 * m * distinctDistancesFrom A x) →
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
      ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

/-- Integer core: some `m ≥ 1` with, eventually, a point `x` with `(m + 3) n < 3 m d(x)` in every admissible set. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
      ∃ x ∈ A, (m + 3) * n < 3 * m * distinctDistancesFrom A x

theorem main : H1 → H2 → type_of% @Erdos654.erdos_654.variants.general_position := fun h1 h2 => h1 h2

end OMA.R_Erdos654_erdos_654_variants_general_position_R2
