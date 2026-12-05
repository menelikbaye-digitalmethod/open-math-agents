import FormalConjectures.ErdosProblems.«544»

-- Reduction Erdos544.erdos_544.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos544_erdos_544_parts_i_R1

open Filter

def H1 : Prop :=
  (
  ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    (∃ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin n), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)) →
    ∃ H : SimpleGraph (Fin (n + M)),
      (∀ u v w : Fin (n + M), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) ∧
      (∀ S : Finset (Fin (n + M)), S.card = k + 1 → ∃ u ∈ S, ∃ v ∈ S, H.Adj u v)
  ) →
  Tendsto (fun k : ℕ ↦ (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
    (SimpleGraph.classicalRamsey 3 k : ℝ)) atTop atTop

def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    (∃ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin n), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)) →
    ∃ H : SimpleGraph (Fin (n + M)),
      (∀ u v w : Fin (n + M), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) ∧
      (∀ S : Finset (Fin (n + M)), S.card = k + 1 → ∃ u ∈ S, ∃ v ∈ S, H.Adj u v)

theorem main : H1 → H2 → type_of% @Erdos544.erdos_544.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos544_erdos_544_parts_i_R1
