import OMAStatements.S_oeis_a400795

/-!
# OEIS A400795: an integer core for the zero density of strongly nontriangular numbers

The target is that the strongly nontriangular numbers are infinite and that their counting
function `c(N)` satisfies `c(N)/N → 0`. `H2` keeps the infiniteness and replaces the limit by the
integer core: for every natural `M`, for all large `N`, `M c(N) ≤ N`. `H1` is the bridge: the
ratio is nonnegative and at most `1/M` eventually, and `M` is chosen with `1/M < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a400795_R2

open Filter

/-- Bridge: `M c(N) ≤ N` eventually for every `M` gives `c(N)/N → 0`. -/
def H1 : Prop :=
  (OMA.S_oeis_a400795.stronglyNontriangular.Infinite ∧
      ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, M * OMA.S_oeis_a400795.initialCount N ≤ N) →
    OMA.S_oeis_a400795.stronglyNontriangular.Infinite ∧
      Filter.Tendsto (fun N : ℕ => (OMA.S_oeis_a400795.initialCount N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0)

/-- Integer core: infinitely many such numbers, and `M c(N) ≤ N` eventually for every `M`. -/
def H2 : Prop :=
  OMA.S_oeis_a400795.stronglyNontriangular.Infinite ∧
    ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, M * OMA.S_oeis_a400795.initialCount N ≤ N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400795.main :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a400795_R2
