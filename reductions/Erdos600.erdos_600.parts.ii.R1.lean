import FormalConjectures.ErdosProblems.«600»

-- Reduction Erdos600.erdos_600.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos600_erdos_600_parts_ii_R1

open Filter
open scoped Topology Classical

def H1 : Prop :=
  (
  ∀ r m : ℕ, 2 ≤ r → 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : ℕ,
    (∀ G : SimpleGraph (Fin n), e ≤ G.edgeFinset.card →
      (∀ u v : Fin n, G.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card) →
      ∃ u v : Fin n, G.Adj u v ∧
        r ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card) →
    ∀ H : SimpleGraph (Fin n), (m + 1) * e ≤ m * H.edgeFinset.card →
      (∀ u v : Fin n, H.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card) →
      ∃ u v : Fin n, H.Adj u v ∧
        r + 1 ≤ (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card
  ) →
  ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun (n : ℕ) ↦ (Erdos600.eFunction n (r + 1) : ℝ) / (Erdos600.eFunction n r : ℝ)) atTop (𝓝 1)

def H2 : Prop :=
  ∀ r m : ℕ, 2 ≤ r → 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : ℕ,
    (∀ G : SimpleGraph (Fin n), e ≤ G.edgeFinset.card →
      (∀ u v : Fin n, G.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card) →
      ∃ u v : Fin n, G.Adj u v ∧
        r ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card) →
    ∀ H : SimpleGraph (Fin n), (m + 1) * e ≤ m * H.edgeFinset.card →
      (∀ u v : Fin n, H.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card) →
      ∃ u v : Fin n, H.Adj u v ∧
        r + 1 ≤ (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card

theorem main : H1 → H2 → type_of% @Erdos600.erdos_600.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos600_erdos_600_parts_ii_R1
