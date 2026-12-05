import FormalConjectures.ErdosProblems.«859»

open Filter Asymptotics

namespace OMA.R_Erdos859_erdos_859_R1

/-- By Cauchy completeness of `ℝ` and passage to the limit `N → ∞`, eliminating the existential
density function `d : ℕ → ℝ`, `DivisorSumSet`, `HasDensity`, and `~[atTop]` reduces Erdős
Problem 859 to an explicit pure-`ℤ` Cauchy condition for each `t ≥ 1` together with a uniform
relative tail bound on the finite counting ratios against `c₁ / (Real.log t) ^ c₂`. -/
def H1 : Prop :=
  (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (∀ t : ℕ, 1 ≤ t → ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → N₀ ≤ N₂ →
        (((Finset.range N₁).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₂ : ℤ) * m -
        (((Finset.range N₂).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₁ : ℤ) * m ≤
          (N₁ * N₂ : ℤ) ∧
        (((Finset.range N₂).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₁ : ℤ) * m -
        (((Finset.range N₁).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₂ : ℤ) * m ≤
          (N₁ * N₂ : ℤ)) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |((((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / (N : ℝ)) -
          c₁ / Real.log t ^ c₂| ≤ (1 / (m : ℝ)) * (c₁ / Real.log t ^ c₂))) →
  ∃ c₁ > 0, ∃ c₂ > (0 : ℝ), ∃ d : ℕ → ℝ, (∀ t > 0, (Erdos859.DivisorSumSet t).HasDensity (d t)) ∧
    (fun (t : ℕ) ↦ d t) ~[atTop] (fun t ↦ c₁ / Real.log t ^ c₂)

/-- There exist `c₁, c₂ > 0` such that for each `t ≥ 1` the subset-sum-of-divisors counting ratio
on `Finset.range N` is Cauchy in pure integer form, and uniformly for large `t` and large `N`
lies within relative error `1 / m` of `c₁ / (Real.log t) ^ c₂`. -/
def H2 : Prop :=
  ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
    (∀ t : ℕ, 1 ≤ t → ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → N₀ ≤ N₂ →
      (((Finset.range N₁).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₂ : ℤ) * m -
      (((Finset.range N₂).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₁ : ℤ) * m ≤
        (N₁ * N₂ : ℤ) ∧
      (((Finset.range N₂).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₁ : ℤ) * m -
      (((Finset.range N₁).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card * N₂ : ℤ) * m ≤
        (N₁ * N₂ : ℤ)) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |((((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / (N : ℝ)) -
        c₁ / Real.log t ^ c₂| ≤ (1 / (m : ℝ)) * (c₁ / Real.log t ^ c₂))

theorem main : H1 → H2 → type_of% @Erdos859.erdos_859 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos859_erdos_859_R1
