import FormalConjectures.ErdosProblems.«929»

-- Reduction Erdos929.erdos_929.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos929_erdos_929_parts_ii_R1

open Filter Asymptotics

def H1 : Prop :=
  (
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ x : ℕ, x ^ m < k ^ (m - 1) →
    ∀ n : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ ∀ p : ℕ, p.Prime → p ≤ x → ¬ (p ∣ n + i)
  ) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (1 - ε) ≤ (Erdos929.S k : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ x : ℕ, x ^ m < k ^ (m - 1) →
    ∀ n : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ ∀ p : ℕ, p.Prime → p ≤ x → ¬ (p ∣ n + i)

theorem main : H1 → H2 → type_of% @Erdos929.erdos_929.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos929_erdos_929_parts_ii_R1
