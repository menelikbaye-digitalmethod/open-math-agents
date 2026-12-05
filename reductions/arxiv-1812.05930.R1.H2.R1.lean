import OMAReductions.R_arxiv_1812_05930_R1
import Mathlib

-- Reduction arxiv-1812.05930.R1.H2.R1 of step arxiv-1812.05930.R1.H2
-- Credit: @PetrouilFan

/-!
# Degree-gap form of the mixed-incidence step

The step assumes a graph with two edges of different incident-block widths
and concludes a weighted induced-matching bound. By the upstream-proved
`incident_card_succ`, the width of the block of an edge `s(a,b)` is
`G.degree a + G.degree b - 1`, so "different widths" is the same as
"different endpoint-degree sums".

`H1` states the step with the width-difference hypothesis replaced by its
endpoint-degree-sum form: two edges with different sums of endpoint degrees.
This is the genuine separable open core. `H2` is the upstream-proved width
lemma. The glue converts the step's width-difference premise into the
degree-sum premise by representing each edge as `s(a,b)` (a `Sym2` induction)
and applying `incident_card_succ`, then applies `H1`.
-/

namespace OMA.R_arxiv_1812_05930_R1_H2_R1

open OMA.S_arxiv_1812_05930
open Classical Filter Real Set SimpleGraph
open scoped Topology

/-- Open core: the step with the mixed-width premise written as a gap between
endpoint-degree sums. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∃ a b : Fin n, G.Adj a b ∧ ∃ c d : Fin n, G.Adj c d ∧
      G.degree a + G.degree b ≠ G.degree c + G.degree d) →
    (∀ A B : Finset (Fin n), G.IsBipartiteWith A B →
      ∃ u ∈ A, 5 * degreeBound G < 8 * G.degree u) →
    ∀ x, feasible G x → ∃ M, inducedMatching G M ∧
      (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C) * M.card

/-- Upstream-proved bridge: the width of an edge block is one less than the
sum of the endpoint degrees. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {a b : Fin n},
    G.Adj a b → (incidentBlock G s(a, b)).card + 1 = G.degree a + G.degree b

theorem main : H1 → H2 → OMA.R_arxiv_1812_05930_R1.H2 := by
  rintro ⟨C, hC, hH1⟩ hwidth
  refine ⟨C, hC, ?_⟩
  intro n G inst hmixed hbip x hx
  letI := inst
  have hdeg :
      ∃ a b : Fin n, G.Adj a b ∧ ∃ c d : Fin n, G.Adj c d ∧
        G.degree a + G.degree b ≠ G.degree c + G.degree d := by
    rcases hmixed with ⟨e, he, f, hf, hne⟩
    have edge_adj : ∀ e ∈ edges G, ∃ a b : Fin n, G.Adj a b ∧ e = s(a, b) := by
      intro e he
      simp only [edges, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.inductionOn with
      | _ a b =>
          refine ⟨a, b, he, rfl⟩
    rcases edge_adj e he with ⟨a, b, hab, rfl⟩
    rcases edge_adj f hf with ⟨c, d, hcd, rfl⟩
    refine ⟨a, b, hab, c, d, hcd, ?_⟩
    have hw1 := hwidth n G hab
    have hw2 := hwidth n G hcd
    omega
  exact hH1 n G hdeg hbip x hx

end OMA.R_arxiv_1812_05930_R1_H2_R1
