import FormalConjectures.ErdosProblems.«943»

-- Reduction Erdos943.erdos_943.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos943_erdos_943_R1

open AdditiveCombinatorics Nat Filter
open scoped Classical

def H1 : Prop :=
  (
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card ^ k ≤ n
  ) →
  ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n in atTop, (sumRep Powerful n) ≤ (n : ℝ)^(o n)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card ^ k ≤ n

theorem main : H1 → H2 → type_of% @Erdos943.erdos_943 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos943_erdos_943_R1
