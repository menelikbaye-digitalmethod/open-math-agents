import FormalConjectures.ErdosProblems.«912»

namespace OMA.R_Erdos912_erdos_912_variants_tao_R1

/--
Reduces Tao's heuristic variant of Erdős Problem 912 (`h(n) ~ √(2π) * (n / log n)^(1/2)`) via
Legendre's formula for `v_p(n!)` to the squared-ratio criterion on the cardinality of distinct
Legendre sums `∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k` over primes `p ≤ n`, eliminating
`Erdos912.h`, `n !`, `Nat.factorization`, `Finsupp.frange`, `Real.sqrt`, `Real.rpow`, and
`Asymptotics.IsEquivalent`.
-/
def H1 : Prop :=
  (∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ n ≥ N₀,
    |((((((Finset.Icc 1 n).filter Nat.Prime).image
        (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card : ℕ) : ℝ) ^ 2 *
        Real.log (n : ℝ) - 2 * Real.pi * (n : ℝ))| * (M : ℝ) ≤
      2 * Real.pi * (n : ℝ)) →
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (Erdos912.h n : ℝ))
    (fun n : ℕ => Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ))

def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ n ≥ N₀,
    |((((((Finset.Icc 1 n).filter Nat.Prime).image
        (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card : ℕ) : ℝ) ^ 2 *
        Real.log (n : ℝ) - 2 * Real.pi * (n : ℝ))| * (M : ℝ) ≤
      2 * Real.pi * (n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos912.erdos_912.variants.tao :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos912_erdos_912_variants_tao_R1
