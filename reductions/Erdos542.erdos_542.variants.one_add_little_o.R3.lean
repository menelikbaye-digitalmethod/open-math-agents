import FormalConjectures.ErdosProblems.«542»

/-!
# Erdős 542 (`1 + o(1)` form): from a fixed-error family to an `o(1)` error term

The target asks for one function `o → 0` such that every lcm-free `A ⊆ {1, …, n}` has
`∑_{a ∈ A} 1/a ≤ 1 + o(n)`. `H2` is the fixed-error family: for every `k` there is `N` such that
for `n ≥ N` every lcm-free `A ⊆ {1, …, n}` has `∑ 1/a ≤ 1 + 1/(k+1)`. `H1` is the diagonal bridge:
pick thresholds `T k`, make them monotone (`U k = max_{i ≤ k} T i + k`), let `K(n)` be the largest
`k ≤ n` with `U k ≤ n`, and set `o(n) = 1/(K(n)+1)` for `n ≥ U 0` and `o(n) = n` below (where the
trivial bound `∑ 1/a ≤ |A| ≤ n` applies). Then `K → ∞`, so `o → 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3

/-- Bridge: the fixed-error family gives a single error term `o → 0` (diagonal argument). -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, Erdos542.IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((k : ℝ) + 1)) →
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

/-- Fixed-error family: for every `k`, eventually every lcm-free set has `∑ 1/a ≤ 1 + 1/(k+1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, Erdos542.IsLcmFree n A →
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → type_of% @Erdos542.erdos_542.variants.one_add_little_o :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3
