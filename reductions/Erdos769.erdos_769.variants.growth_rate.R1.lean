import FormalConjectures.ErdosProblems.«769»

namespace OMA.R_Erdos769_erdos_769_variants_growth_rate_R1

/--
Reduces Erdős Problem 769 (`variants.growth_rate`: existence of the cube-tiling cutoff limit
`lim_{n → ∞} log c(n) / (n * log n)`) via completeness of `ℝ` to an explicit Cauchy criterion
eliminating the unknown limit `γ : ℝ`, `Filter.Tendsto`, and `nhds`.
-/
def H1 : Prop :=
  (∃ c : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → Erdos769.IsCutoff n (c n)) ∧
    ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀,
      |Real.log (c m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) -
        Real.log (c n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))| * (M : ℝ) ≤ 1) →
  ∃ c : ℕ → ℕ, (∀ n, 0 < n → Erdos769.IsCutoff n (c n)) ∧
    ∃ γ : ℝ, Filter.Tendsto (fun n : ℕ => Real.log (c n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds γ)

def H2 : Prop :=
  ∃ c : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → Erdos769.IsCutoff n (c n)) ∧
    ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀,
      |Real.log (c m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) -
        Real.log (c n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))| * (M : ℝ) ≤ 1

theorem main : H1 → H2 → type_of% @Erdos769.erdos_769.variants.growth_rate :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos769_erdos_769_variants_growth_rate_R1
