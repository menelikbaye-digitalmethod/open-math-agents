import FormalConjectures.GreensOpenProblems.«16»

/-!
# Green Problem 16 (Zhao's question): an integer core for `g(N) ≥ N^{1/3 - o(1)}`

The target asks for an error function `h → 0` with `g(N) ≥ N^{1/3 - h(N)}` eventually. `H2` is
the integer core: for every `j`, eventually `g(N) ≥ 1` and `N^{j+1} ≤ g(N)^{3(j+1)} N^3`, i.e.
`log g(N) / log N ≥ 1/3 - 1/(j+1)`. `H1` is the bridge: take
`h(N) = max(0, 1/3 - log g(N) / log N)`; then `N^{1/3 - h(N)} ≤ N^{log g(N)/log N} = g(N)` for
`N ≥ 2`, and the integer bounds give `0 ≤ h(N) ≤ 1/(j+1)` eventually for every `j`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green16_zhao_question_R1

open Finset Real Filter Topology

/-- Bridge: integer bounds `N^{j+1} ≤ g(N)^{3(j+1)} N^3` for every `j` give `g(N) ≥ N^{1/3 - o(1)}`. -/
def H1 : Prop :=
  (∀ j : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      1 ≤ Green16.g N ∧ N ^ (j + 1) ≤ Green16.g N ^ (3 * (j + 1)) * N ^ 3) →
    ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, (Green16.g N : ℝ) ≥ (N : ℝ) ^ (1 / 3 - h N)

/-- Integer core: `log g(N) / log N ≥ 1/3 - 1/(j+1)` eventually, cleared to `ℕ`. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    1 ≤ Green16.g N ∧ N ^ (j + 1) ≤ Green16.g N ^ (3 * (j + 1)) * N ^ 3

theorem main : H1 → H2 → type_of% @Green16.zhao_question := fun h1 h2 => h1 h2

end OMA.R_Green16_zhao_question_R1
