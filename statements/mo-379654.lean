import Mathlib

/-! Source: https://mathoverflow.net/questions/379654 -/

namespace OMA.S_mo_379654

/-- A tree subgraph with vertex set S, represented on the ambient vertex type. -/
def IsTreeOn {V : Type} (T : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ T.IsAcyclic ∧
    (∀ ⦃u v⦄, T.Adj u v → u ∈ S ∧ v ∈ S) ∧
    (∀ u ∈ S, ∀ v ∈ S, T.Reachable u v)

/-- Total vertex counts of three trees covering all edges of G. -/
def coverSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { m | ∃ (T₁ T₂ T₃ : SimpleGraph V) (S₁ S₂ S₃ : Set V),
      T₁ ≤ G ∧ T₂ ≤ G ∧ T₃ ≤ G ∧ G ≤ T₁ ⊔ T₂ ⊔ T₃ ∧
      IsTreeOn T₁ S₁ ∧ IsTreeOn T₂ S₂ ∧ IsTreeOn T₃ S₃ ∧
      m = S₁.ncard + S₂.ncard + S₃.ncard }

/-- The optimal upper bound on the sum of the vertex counts of three covering trees is three times the ambient vertex count. Attainment holds for every connected graph admitting such a cover, including the planar graphs in the question. -/
theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
  (coverSizes G).Nonempty → IsGreatest (coverSizes G) (3 * Nat.card V) := by sorry

end OMA.S_mo_379654
