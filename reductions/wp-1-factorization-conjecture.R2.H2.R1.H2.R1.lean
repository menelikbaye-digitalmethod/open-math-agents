import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1

-- Reduction wp-1-factorization-conjecture.R2.H2.R1.H2.R1 of step wp-1-factorization-conjecture.R2.H2.R1.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: even n ≥ 4, (n - 1)-regular graphs on 2n vertices with no sparse balanced cut are class 1.
-- The near-bipartite shape (a balanced split with few edges inside the halves) is split off here.
--   H1: graphs with a balanced split having at most (n - 2)/4 edges inside each half. Provable for all n:
--       pair each inside edge of A with one of Aᶜ, extend each pair to a perfect matching by cross edges
--       (Hall, by minimum degree), and colour the remaining regular bipartite graph by König.
--   H2: the remaining graphs: every balanced split is crossed by more than n/2 edges and has more than
--       (n - 2)/4 edges inside a half. Open (contains the near-K_{n-1} / near-K_{n+1} odd cuts).

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card ≤ n - 2 →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n - 2 < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n hev hn G _ hreg hcross
  by_cases hA : ∃ A : Finset (Fin (2 * n)), A.card = n ∧
      2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card ≤ n - 2
  · obtain ⟨A, hAc, hin⟩ := hA
    exact h1 n hev hn G hreg A hAc hin
  · push Not at hA
    exact h2 n hev hn G hreg hcross hA

end OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1
