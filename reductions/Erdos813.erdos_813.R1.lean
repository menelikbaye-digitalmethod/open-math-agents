import FormalConjectures.ErdosProblems.«813»

-- Reduction Erdos813.erdos_813.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos813_erdos_813_R1

open Filter Asymptotics

def H1 : Prop :=
  (
  (∃ a K₁ N₁ : ℕ, 1 ≤ a ∧ 1 ≤ K₁ ∧ ∀ n : ℕ, N₁ ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) →
    ∃ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
      n ^ (a + 3) ≤ (K₁ * C.card) ^ (3 * a)) ∧
  (∃ b K₂ N₂ : ℕ, 3 ≤ b ∧ 1 ≤ K₂ ∧ ∀ n : ℕ, N₂ ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) ∧
    ∀ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) →
      C.card ^ (2 * b) ≤ K₂ ^ (2 * b) * n ^ (b - 2))
  ) →
  ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 + c₁ : ℝ)) =O[atTop] (fun n ↦ (Erdos813.h n : ℝ)) ∧
      (fun n : ℕ ↦ (Erdos813.h n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (1 / 2 - c₂ : ℝ))

def H2 : Prop :=
  (∃ a K₁ N₁ : ℕ, 1 ≤ a ∧ 1 ≤ K₁ ∧ ∀ n : ℕ, N₁ ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) →
    ∃ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
      n ^ (a + 3) ≤ (K₁ * C.card) ^ (3 * a)) ∧
  (∃ b K₂ N₂ : ℕ, 3 ≤ b ∧ 1 ≤ K₂ ∧ ∀ n : ℕ, N₂ ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) ∧
    ∀ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) →
      C.card ^ (2 * b) ≤ K₂ ^ (2 * b) * n ^ (b - 2))

theorem main : H1 → H2 → type_of% @Erdos813.erdos_813 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos813_erdos_813_R1
