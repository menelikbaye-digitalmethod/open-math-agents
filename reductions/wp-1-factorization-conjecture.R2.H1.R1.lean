import OMAReductions.R_wp_1_factorization_conjecture_R2

-- Reduction wp-1-factorization-conjecture.R2.H1.R1 of step wp-1-factorization-conjecture.R2.H1.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: for odd n ≥ 3, every n-regular graph on 2n vertices is class 1. For such graphs an odd
-- vertex set S has slack e(S, Sᶜ) - n = (s - 1)(n - s) + 2·(non-edges inside the smaller side),
-- s = size of the smaller side, so every odd cut of slack below 2(n - 3) is a balanced split
-- A | Aᶜ (|A| = n) into two near-cliques K_n - H_A, K_n - H_B; this is where all extremal and
-- near-extremal graphs live (Csaba–Kühn–Lo–Osthus–Treglown treat it as a separate case).
--   H1: graphs with a balanced split crossed by at most (3n - 3)/2 edges (slack ≤ (n - 3)/2).
--       Provable for all n by colouring the cross edges first (Vizing, classes of size 1 and 3)
--       and absorbing any such boundary on each side by a detachment argument.
--   H2: graphs in which every balanced split is crossed by more than (3n - 3)/2 edges.
--       This contains the far-from-extremal (robustly expanding) graphs; open.

namespace OMA.R_wp_1_factorization_conjecture_R2_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 3 * n - 3 →
          Nonempty (G.lineGraph.Coloring (Fin n))

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n - 3 < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
          Nonempty (G.lineGraph.Coloring (Fin n))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2.H1 := by
  intro h1 h2 n hodd hn G _ hreg
  by_cases hA : ∃ A : Finset (Fin (2 * n)), A.card = n ∧
      2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 3 * n - 3
  · obtain ⟨A, hAc, hcut⟩ := hA
    exact h1 n hodd hn G hreg A hAc hcut
  · push Not at hA
    exact h2 n hodd hn G hreg hA

end OMA.R_wp_1_factorization_conjecture_R2_H1_R1
