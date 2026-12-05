import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Finset.Card

/-!
# Square-bracket partition relations at inaccessible cardinals

Source: https://mathoverflow.net/questions/280519
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The title asks whether the two partition relations are equivalent at a strongly
inaccessible cardinal. With two colours, omitting a colour on a full-size subset
means that the subset is homogeneous. The implication from two colours to
cardinally many colours is known.
-/

namespace OMA.S_mo_280519

universe u v

/-- Every colouring of unordered pairs has a full-size subset omitting a colour. -/
def OmitsColourOnLargeSet (X : Type u) (Colour : Type v) : Prop :=
  ∀ c : {s : Finset X // s.card = 2} → Colour,
    ∃ (H : Set X) (a : Colour), Cardinal.mk H = Cardinal.mk X ∧
      ∀ s : {s : Finset X // s.card = 2}, (↑s.val : Set X) ⊆ H → c s ≠ a

theorem main :
    ∀ X : Type u, (Cardinal.mk X).IsInaccessible →
      OmitsColourOnLargeSet X X → OmitsColourOnLargeSet X (Fin 2) := by
  sorry

end OMA.S_mo_280519
