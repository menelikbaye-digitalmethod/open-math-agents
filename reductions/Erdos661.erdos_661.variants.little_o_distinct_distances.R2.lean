import FormalConjectures.ErdosProblems.«661»

/-!
# Erdős Problem 661 (little-o variant): an integer core for the `o(·)` comparison

The target says the minimal number of cross distances between two disjoint `n`-point sets in the
plane is `o` of the minimal number of distinct distances of `2n` points. `H2` is the integer core:
for every natural `M`, for all large `n`, `M · cross(n) ≤ distinct(2n)`. `H1` is the bridge: for
`c > 0` pick `M` with `1/M < c`; then `cross(n) ≤ distinct(2n)/M ≤ c · distinct(2n)` eventually,
which is `isLittleO_iff`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2

open Filter EuclideanGeometry

/-- Bridge: the integer multiplicative gap for every `M` gives the `o(·)` statement. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      M * Erdos661.minimalCrossDistances ℝ² n ≤ minimalDistinctDistances ℝ² (2 * n)) →
    (fun n => (Erdos661.minimalCrossDistances ℝ² n : ℝ)) =o[atTop]
      (fun n => (minimalDistinctDistances ℝ² (2 * n) : ℝ))

/-- Integer core: `M · cross(n) ≤ distinct(2n)` for all large `n`, for every `M`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    M * Erdos661.minimalCrossDistances ℝ² n ≤ minimalDistinctDistances ℝ² (2 * n)

theorem main : H1 → H2 → type_of% @Erdos661.erdos_661.variants.little_o_distinct_distances :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2
