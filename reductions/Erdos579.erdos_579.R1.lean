import FormalConjectures.ErdosProblems.«579»

-- Reduction Erdos579.erdos_579.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos579_erdos_579_R1

open Filter SimpleGraph
open scoped Classical

def H1 : Prop :=
  (
  ∀ d : ℕ, 1 ≤ d → ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      (∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
        ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
           G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
           G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂)) →
      2 * n ^ 2 ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card →
      ∃ S : Finset (Fin n), n ≤ k * S.card ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  ) →
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), Erdos579.octahedron.Free G →
      δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
        c * n ≤ (G.indepNum : ℝ)

def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      (∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
        ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
           G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
           G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂)) →
      2 * n ^ 2 ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card →
      ∃ S : Finset (Fin n), n ≤ k * S.card ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

theorem main : H1 → H2 → type_of% @Erdos579.erdos_579 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos579_erdos_579_R1
