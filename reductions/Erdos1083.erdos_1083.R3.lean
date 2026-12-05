import FormalConjectures.ErdosProblems.«1083»

/-!
# Erdős Problem 1083: an integer core for `D_d(n) = n^{2/d - o(1)}`

The target asks for a real error function `o = o(1)` with `D_d(n) = n^{2/d - o(n)}` eventually.
`H2` is the integer core: for every `d ≥ 3` and `j`, eventually `D = D_d(n) ≥ 1`,
`D^{d(j+1)} ≤ n^{2(j+1)+d}` and `n^{2(j+1)} ≤ D^{d(j+1)} n^d`, i.e.
`|log D / log n - 2/d| ≤ 1/(j+1)`. `H1` is the bridge: take `o(n) = 2/d - log D / log n`; then
`n^{2/d - o(n)} = n^{log D / log n} = D` for `n ≥ 2`, and the integer bounds give `|o(n)| ≤ 1/(j+1)`
eventually for every `j`, i.e. `o → 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1083_erdos_1083_R3

open Filter
open scoped EuclideanGeometry

/-- Bridge: two-sided integer power bounds for every `j` give the exponent `2/d - o(1)`. -/
def H1 : Prop :=
  (∀ d : ℕ, 3 ≤ d → ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      1 ≤ minimalDistinctDistances (ℝ^d) n ∧
      minimalDistinctDistances (ℝ^d) n ^ (d * (j + 1)) ≤ n ^ (2 * (j + 1) + d) ∧
      n ^ (2 * (j + 1)) ≤ minimalDistinctDistances (ℝ^d) n ^ (d * (j + 1)) * n ^ d) →
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)

/-- Integer core: `log D_d(n) / log n` is within `1/(j+1)` of `2/d` eventually, cleared to `ℕ`. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    1 ≤ minimalDistinctDistances (ℝ^d) n ∧
    minimalDistinctDistances (ℝ^d) n ^ (d * (j + 1)) ≤ n ^ (2 * (j + 1) + d) ∧
    n ^ (2 * (j + 1)) ≤ minimalDistinctDistances (ℝ^d) n ^ (d * (j + 1)) * n ^ d

theorem main : H1 → H2 → type_of% @Erdos1083.erdos_1083 := fun h1 h2 => h1 h2

end OMA.R_Erdos1083_erdos_1083_R3
