import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib

-- Reduction opg-seymours-self-minor-conjecture.R1 of Seymour's self-minor conjecture
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The three cases of a classical trichotomy for a countably infinite graph G:
-- either some finite vertex set F meets every edge of G (then an infinite twin class
-- outside F yields a shift model, H2), or G admits a countable clique model (then the
-- clique branch sets can be relabelled along an injection of V into the positive
-- naturals, leaving the vertices of the skipped branch set unused, H1), or neither
-- holds, which is the open core of the conjecture (H3). Each case gives a proper
-- self-minor model. The case split in main is exhaustive, so proving H1, H2 and H3
-- closes the conjecture for countably infinite graphs.
--
-- H1 and H2 are provable with the arguments above; H3 is exactly the remaining open
-- difficulty (no finite cover, no clique model; e.g. rays, trees, one-ended grids).

namespace OMA.R_opg_seymours_self_minor_conjecture_R1

open OMA.S_opg_seymours_self_minor_conjecture

/-- Case 1: G admits a countable clique model, i.e. countably many pairwise disjoint
nonempty connected branch sets with an edge of G between every two of them. Then G is a
proper minor of itself. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ C : ℕ → Set V,
    (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
    (Pairwise fun i j => Disjoint (C i) (C j)) ∧
    (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Case 2: some finite vertex set meets every edge of G. Then G is a proper minor of
itself. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Case 3, the open core: G has neither a finite vertex cover nor a countable clique
model. Then G is a proper minor of itself. -/
def H3 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (¬ ∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
  (¬ ∃ C : ℕ → Set V,
    (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
    (Pairwise fun i j => Disjoint (C i) (C j)) ∧
    (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro h1 h2 h3 V _ _ G
  by_cases hF : ∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F
  · exact h2 V G hF
  · by_cases hC : ∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)
    · exact h1 V G hC
    · exact h3 V G hF hC

end OMA.R_opg_seymours_self_minor_conjecture_R1
