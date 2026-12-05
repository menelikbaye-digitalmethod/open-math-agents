import FormalConjectures.ErdosProblems.«424»

/-!
# Erdős Problem 424 (exact density): an integer core

With `c(n) = #{m < n : m ∈ S}` for the generated set `S`, the target is that `S` has a positive
natural density. `H2` is the integer core: an integer Cauchy condition (for every `M > 0` some
`N > 0` with `M |c(N) n - c(n) N| ≤ N n` for `n ≥ N`) and a linear lower bound `n ≤ K c(n)` for
large `n`, with a natural `K > 0`. `H1` is the bridge: `c(n)/n` is Cauchy, so it converges by
completeness, and its limit is at least `1/K > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R2

open Filter
open scoped Topology

/-- Bridge: integer Cauchy core plus `n ≤ K c(n)` gives a positive density. -/
def H1 : Prop :=
  ((∀ M : ℕ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
        (M : ℤ) * |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℤ) * n -
          ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℤ) * N| ≤ (N : ℤ) * n) ∧
      (∃ K : ℕ, 0 < K ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁, n ≤ K * (Erdos424.generatedSet ∩ Set.Iio n).ncard)) →
    Erdos424.generatedSet.HasPosDensity

/-- Integer core: Cauchy condition on `c(n)/n` in integer form, and `n ≤ K c(n)` eventually. -/
def H2 : Prop :=
  (∀ M : ℕ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      (M : ℤ) * |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℤ) * n -
        ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℤ) * N| ≤ (N : ℤ) * n) ∧
    (∃ K : ℕ, 0 < K ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁, n ≤ K * (Erdos424.generatedSet ∩ Set.Iio n).ncard)

theorem main : H1 → H2 → type_of% @Erdos424.erdos_424.variants.exact_density :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos424_erdos_424_variants_exact_density_R2
