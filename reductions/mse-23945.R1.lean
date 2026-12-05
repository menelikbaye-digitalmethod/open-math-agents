import OMAStatements.S_mse_23945
import Mathlib

/-!
# Reduction of Math.SE 23945 (reconstruction of graphs with no K_4 minor)

If `G` and `H` are both `r`-regular and have the same deck, take any vertex `v` and an
isomorphism `φ : G - v ≃ H - σ v`. A vertex `u ≠ v` has degree `r - 1` in `G - v` exactly when
it is adjacent to `v`, and the same holds in `H - σ v`; `φ` preserves degrees, so it extends by
`v ↦ σ v` to an isomorphism `G ≃ H` (Kelly's argument for regular graphs). `H1` is this case; it
needs no minor condition.

`H2` is the remaining case: hypomorphic pairs without a `K_4` minor that are not both
`r`-regular for a common `r`. By Kelly's lemma the deck determines the degree sequence, so these
are exactly the pairs with `G` not regular; this is where the question (reconstruction of
series-parallel graphs) lives.
-/

namespace OMA.R_mse_23945_R1

open OMA.S_mse_23945

/-- Regular graphs (of the same degree) with the same deck are isomorphic. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], 3 ≤ Fintype.card V →
    ∀ (G H : SimpleGraph V) (r : ℕ),
      (∀ x, (G.neighborSet x).ncard = r) → (∀ x, (H.neighborSet x).ncard = r) →
      SameDeck G H → Nonempty (G ≃g H)

/-- The open case: pairs without a `K_4` minor that are not both regular of a common degree. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 3 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      (¬ ∃ r : ℕ, (∀ x, (G.neighborSet x).ncard = r) ∧ (∀ x, (H.neighborSet x).ncard = r)) →
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → type_of% @OMA.S_mse_23945.main := by
  intro h1 h2 V _ hV G H hG hH hD
  by_cases h : ∃ r : ℕ, (∀ x, (G.neighborSet x).ncard = r) ∧ (∀ x, (H.neighborSet x).ncard = r)
  · obtain ⟨r, hr1, hr2⟩ := h
    exact h1 V hV G H r hr1 hr2 hD
  · exact h2 V hV G H h hG hH hD

end OMA.R_mse_23945_R1
