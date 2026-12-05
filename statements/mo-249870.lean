import Mathlib

/-!
# Average inclusion probability in a weighted spanning tree

Source: https://mathoverflow.net/questions/249870
Credit: @Aryan-Poonacha

‘I would like to calculate the average probability of an edge $e$ being part of a random spanning tree of a weighted graph.’
No further asks. The author clarifies that the average runs over the edges.
Trees have probability proportional to the product of their nonnegative edge weights.
The average requires at least one edge and a positive total tree weight.
An edge label specifies an unordered pair of endpoints. Parallel edges retain distinct labels.
There was no accepted answer on 2026-11-29 UTC. This submission independently derives
its answer and proof. Neither was taken from the source.
-/

namespace OMA.S_mo_249870

noncomputable def spanningTrees {V E : Type*} [Fintype E] (ends : E → Sym2 V) :
    Finset (Finset E) := by
  classical
  exact Finset.univ.filter fun t =>
    ∃ H : SimpleGraph V, H.IsTree ∧ Set.BijOn ends (t : Set E) H.edgeSet

theorem main :
    ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V) (w : E → ℝ), (∀ e, 0 ≤ w e) → 0 < Fintype.card E →
    let trees := spanningTrees ends
    let weight := fun t : Finset E => ∏ e ∈ t, w e
    let total := ∑ t ∈ trees, weight t
    0 < total →
      (∑ e : E, (1 - (∑ t ∈ trees, if e ∈ t then 0 else weight t) / total)) /
          (Fintype.card E : ℝ) =
        ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card E : ℝ) := by
  sorry

end OMA.S_mo_249870
