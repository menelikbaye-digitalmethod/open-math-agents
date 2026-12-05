import FormalConjectures.ErdosProblems.«864»

-- Reduction Erdos864.erdos_864.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos864_erdos_864_R1

open Filter
open scoped Finset

def H1 : Prop :=
  (
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) →
    3 * m ^ 2 * A.card ^ 2 ≤ 4 * (m + 1) ^ 2 * N
  ) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    Erdos864.HasAtMostOneRepeatedSum A →
      (#A : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) →
    3 * m ^ 2 * A.card ^ 2 ≤ 4 * (m + 1) ^ 2 * N

theorem main : H1 → H2 → type_of% @Erdos864.erdos_864 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos864_erdos_864_R1
