import OMAReductions.R_Erdos642_erdos_642_R1

-- Credit: @ashwal

/-! # A four-connected four-uniform incidence reduction of Erdős 642 -/
namespace OMA.R_Erdos642_erdos_642_R1_H1_R1
open scoped Classical

/-- Linear row bound for the remaining high-column-degree incidence systems. Every proper two-bag cover of the columns has
at least four shared columns and crossing rows in total. -/
def H1 : Prop :=
  ∃ N d C : ℕ, ∀ (V : Type) [Fintype V] (R T : Finset V) (F : V → Finset V),
    Disjoint R T → (∀ x ∈ R, F x ⊆ T ∧ (F x).card = 4) →
    Erdos642.CyclesHaveMoreVerticesThanChords (SimpleGraph.fromRel (fun x y => x ∈ R ∧ y ∈ F x)) →
    N ≤ R.card + T.card → (∀ y ∈ T, d < (R.filter (fun x => y ∈ F x)).card) →
    (∀ A B : Finset V, A ⊂ T → B ⊂ T → A ∪ B = T →
      4 ≤ (A ∩ B).card + (R.filter (fun x => ¬ F x ⊆ A ∧ ¬ F x ⊆ B)).card) →
    R.card ≤ C*T.card

/-- Transfer by breaking separations, pruning columns, and counting incidences. -/
def H2 : Prop :=
  ∀ N d C : ℕ, (∀ (V : Type) [Fintype V] (R T : Finset V) (F : V → Finset V),
    Disjoint R T → (∀ x ∈ R, F x ⊆ T ∧ (F x).card = 4) →
    Erdos642.CyclesHaveMoreVerticesThanChords (SimpleGraph.fromRel (fun x y => x ∈ R ∧ y ∈ F x)) →
    N ≤ R.card + T.card → (∀ y ∈ T, d < (R.filter (fun x => y ∈ F x)).card) →
    (∀ A B : Finset V, A ⊂ T → B ⊂ T → A ∪ B = T →
      4 ≤ (A ∩ B).card + (R.filter (fun x => ¬ F x ⊆ A ∧ ¬ F x ⊆ B)).card) →
    R.card ≤ C*T.card) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Erdos642.CyclesHaveMoreVerticesThanChords G →
      G.edgeSet.ncard ≤ (16*(max 3 (max (4*C) (max N d))+1)+3)*n

theorem main : H1 → H2 → OMA.R_Erdos642_erdos_642_R1.H1 := by
  rintro ⟨N,d,C,h⟩ tr
  refine ⟨((16*(max 3 (max (4*C) (max N d))+1)+3 : ℕ) : ℝ), ?_⟩
  intro n G hG
  exact_mod_cast tr N d C h n G hG
end OMA.R_Erdos642_erdos_642_R1_H1_R1
