import FormalConjectures.ErdosProblems.«408»

namespace OMA.R_Erdos408_erdos_408_parts_ii_R2

/-- Using the monotone absorption equivalence `Erdos408.f n ≤ k ↔ Nat.totient^[k] n = 1`
(for `n, k ≥ 1`) and comparing `Real.log n` to `Nat.log 2 n` eliminates `Erdos408.f`, `sInf`,
`Real.log`, and `Set.HasDensity`, reducing Erdős Problem 408(ii) to pure-`ℕ` density-1
concentration of iterated totient absorption at rational multiples of `Nat.log 2 n`. -/
def H1 : Prop :=
  (∃ β : ℝ, 0 ≤ β ∧
      ∀ (p₁ : ℤ) (p₂ q : ℕ), 1 ≤ q → (p₁ : ℝ) < β * (q : ℝ) → β * (q : ℝ) < (p₂ : ℝ) →
        ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (m - 1) * N ≤ m * ((Finset.range N).filter (fun n =>
            Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 ∧
            (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n))).card) →
  ∃ α : ℝ, ∀ ε > (0 : ℝ), {n : ℕ | |(Erdos408.f n : ℝ) / Real.log n - α| < ε}.HasDensity 1

/-- There exists `β ≥ 0` such that for all rational brackets `p₁ / q < β < p₂ / q`, almost all
`n` (in pure-`ℕ` counting density) reach `1` within `⌊p₂ * Nat.log 2 n / q⌋` totient iterates
and remain `≥ 2` after `⌊p₁ * Nat.log 2 n / q⌋` iterates whenever `p₁ > 0`. -/
def H2 : Prop :=
  ∃ β : ℝ, 0 ≤ β ∧
    ∀ (p₁ : ℤ) (p₂ q : ℕ), 1 ≤ q → (p₁ : ℝ) < β * (q : ℝ) → β * (q : ℝ) < (p₂ : ℝ) →
      ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (m - 1) * N ≤ m * ((Finset.range N).filter (fun n =>
          Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 ∧
          (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n))).card

theorem main : H1 → H2 → type_of% @Erdos408.erdos_408.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos408_erdos_408_parts_ii_R2
