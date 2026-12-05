import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1
import Mathlib

-- Reduction TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2
-- Credit: @UrielSC26

/-! Target: Tuza's bound for graphs with `ν ≥ 3` and no reducible triangle. A triangle `T` is
reducible when two edges of `G` meet every triangle sharing an edge with `T`.

`H1`: a graph with `ν = 3` always has a reducible triangle. So the target is empty for `ν = 3`,
and together with the parent reduction this gives Tuza's bound for every graph with `ν = 3`.
`H2`: the target for `ν ≥ 4`.

`K5` (`ν = 2`) and `K6` (`ν = 4`) have no reducible triangle, so `H1` is special to `ν = 3` and
`H2` is not vacuous. `H1` is proved in the step file. `H2` is the open part: it is the conjecture
on the graphs where the one-triangle reduction fails, which includes the hard dense case. -/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1

open TuzaConjecture

/-- Every graph with exactly three pairwise edge-disjoint triangles has a reducible triangle: a
triangle `T` and two edges `e`, `f` that meet every triangle sharing an edge with `T`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 3 →
    ∃ T : Finset V, G.IsNClique 3 T ∧ ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet,
      ∀ t : Finset V, G.IsNClique 3 t → 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
        (∀ x ∈ e, x ∈ t) ∨ (∀ x ∈ f, x ∈ t)

/-- Tuza's bound for graphs with `ν ≥ 4` and no reducible triangle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 4 ≤ trianglePackingNumber G →
    (∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t)) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hν hirr
  rcases Nat.lt_or_ge (trianglePackingNumber G) 4 with hlt | hge
  · -- `ν = 3`: a reducible triangle contradicts the hypothesis
    exfalso
    obtain ⟨T, hT, e, he, f, hf, hcov⟩ := h1 V G (by omega)
    obtain ⟨t, ht, hsh, hne, hnf⟩ := hirr T hT e he f hf
    rcases hcov t ht hsh with h | h
    · exact hne h
    · exact hnf h
  · exact h2 V G hge hirr

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1
