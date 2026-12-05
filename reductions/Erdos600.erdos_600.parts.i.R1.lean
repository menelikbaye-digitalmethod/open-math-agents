import FormalConjectures.ErdosProblems.«600»

-- Reduction Erdos600.erdos_600.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos600_erdos_600_parts_i_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (
  ∀ r M : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : ℕ,
    (∃ G : SimpleGraph (Fin n), e ≤ G.edgeFinset.card ∧
      ∀ u v : Fin n, G.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card ∧
        (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card < r) →
    ∃ H : SimpleGraph (Fin n), e + M ≤ H.edgeFinset.card ∧
      ∀ u v : Fin n, H.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card ∧
        (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card < r + 1
  ) →
  ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun (n : ℕ) ↦ (Erdos600.eFunction n (r + 1) : ℝ) - (Erdos600.eFunction n r : ℝ)) atTop atTop

def H2 : Prop :=
  ∀ r M : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : ℕ,
    (∃ G : SimpleGraph (Fin n), e ≤ G.edgeFinset.card ∧
      ∀ u v : Fin n, G.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card ∧
        (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card < r) →
    ∃ H : SimpleGraph (Fin n), e + M ≤ H.edgeFinset.card ∧
      ∀ u v : Fin n, H.Adj u v →
        1 ≤ (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card ∧
        (Finset.univ.filter fun w : Fin n => H.Adj u w ∧ H.Adj v w).card < r + 1

theorem main : H1 → H2 → type_of% @Erdos600.erdos_600.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos600_erdos_600_parts_i_R1
