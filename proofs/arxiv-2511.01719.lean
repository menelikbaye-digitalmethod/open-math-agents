import OMAStatements.S_arxiv_2511_01719
import Mathlib

namespace D2511
open OMA.S_arxiv_2511_01719

def E : List (Fin 13 × Fin 13) :=
  [(0,6),(0,7),(0,9),(0,10),(1,7),(1,8),(1,9),(2,7),(2,9),(2,10),(2,11),
   (3,6),(3,7),(3,9),(3,10),(4,7),(4,9),(4,10),(4,11),(5,7),(5,10),(5,12)]

def T : SimpleGraph (Fin 13) := SimpleGraph.fromRel fun a b => (a, b) ∈ E
instance : DecidableRel T.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)))

def S1 : Finset (Fin 13) := {1, 8}
def S2 : Finset (Fin 13) := {5, 12}
def S3 : Finset (Fin 13) := {0, 3, 6}
def S4 : Finset (Fin 13) := {2, 4, 11}

theorem nbh : ∀ u, (T.Adj 8 u → u ∈ S1) ∧ (T.Adj 12 u → u ∈ S2) ∧
    (T.Adj 6 u → u ∈ S3) ∧ (T.Adj 11 u → u ∈ S4) := by decide

theorem only_dom : ∀ a ∈ S1, ∀ b ∈ S2, ∀ c ∈ S3, ∀ d ∈ S4,
    ({a, b, c, d} : Finset (Fin 13)).card = 4 ∧
      (IsDominating T {a, b, c, d} → ({a, b, c, d} : Finset (Fin 13)) = {1, 5, 6, 11}) := by
  unfold IsDominating; decide

theorem dom0 : IsDominating T {1, 5, 6, 11} := by unfold IsDominating; decide
theorem stats : (∀ v, ∃ u, T.Adj v u) ∧ ∑ v, T.degree v = 44 ∧ bound 13 4 = 21 := by decide

end D2511

open D2511 OMA.S_arxiv_2511_01719 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_01719.main) := by
  intro H
  have hit {D} (hD : IsDominating T D) (v : Fin 13) (S : Finset (Fin 13)) (hv : v ∈ S)
      (hS : ∀ u, T.Adj v u → u ∈ S) : ∃ x ∈ S, x ∈ D := by
    rcases hD v with h | ⟨u, hu, ha⟩
    · exact ⟨v, hv, h⟩
    · exact ⟨u, hS u ha, hu⟩
  have hsub {D} (hD : IsDominating T D) :
      ∃ a ∈ S1, ∃ b ∈ S2, ∃ c ∈ S3, ∃ d ∈ S4, ({a, b, c, d} : Finset _) ⊆ D := by
    obtain ⟨a, ha, haD⟩ := hit hD 8 S1 (by decide) fun u => (nbh u).1
    obtain ⟨b, hb, hbD⟩ := hit hD 12 S2 (by decide) fun u => (nbh u).2.1
    obtain ⟨c, hc, hcD⟩ := hit hD 6 S3 (by decide) fun u => (nbh u).2.2.1
    obtain ⟨d, hd, hdD⟩ := hit hD 11 S4 (by decide) fun u => (nbh u).2.2.2
    refine ⟨a, ha, b, hb, c, hc, d, hd, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hum : HasUniqueMinDominatingSet T 4 := by
    refine ⟨fun D hD => ?_, ⟨{1, 5, 6, 11}, ⟨dom0, by decide⟩, fun D ⟨hD, hc⟩ => ?_⟩⟩
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, hs⟩ := hsub hD
      exact (only_dom a ha b hb c hc d hd).1 ▸ Finset.card_le_card hs
    · obtain ⟨a, ha, b, hb, c, hc', d, hd, hs⟩ := hsub hD
      have heq := Finset.eq_of_subset_of_card_le hs
        (by rw [hc, (only_dom a ha b hb c hc' d hd).1])
      exact heq ▸ (only_dom a ha b hb c hc' d hd).2 (heq ▸ hD)
  have hcol : T.Colorable 2 := ⟨SimpleGraph.Coloring.mk
    (fun v => if v.1 < 6 then (0 : Fin 2) else 1) (by intro v w; revert v w; decide)⟩
  have hle := H 13 4 (by decide) (by decide) T hcol stats.1 hum
  have hed := T.sum_degrees_eq_twice_card_edges
  have := stats.2.1; have := stats.2.2
  omega
