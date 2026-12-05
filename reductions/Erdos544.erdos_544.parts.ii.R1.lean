import FormalConjectures.ErdosProblems.«544»

-- Reduction Erdos544.erdos_544.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos544_erdos_544_parts_ii_R1

open Filter

def H1 : Prop :=
  (
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    (∀ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
    ∀ H : SimpleGraph (Fin (n + k / m)),
      (∀ u v w : Fin (n + k / m), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) →
      ∃ S : Finset (Fin (n + k / m)), S.card = k + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v
  ) →
  (fun k : ℕ ↦ (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
    (SimpleGraph.classicalRamsey 3 k : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    (∀ G : SimpleGraph (Fin n),
      (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
    ∀ H : SimpleGraph (Fin (n + k / m)),
      (∀ u v w : Fin (n + k / m), ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) →
      ∃ S : Finset (Fin (n + k / m)), S.card = k + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

theorem main : H1 → H2 → type_of% @Erdos544.erdos_544.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos544_erdos_544_parts_ii_R1
