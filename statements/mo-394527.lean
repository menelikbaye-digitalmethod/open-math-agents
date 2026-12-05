import Mathlib
/-! Density with respect to a family of diagrams, versus a class of weights
https://mathoverflow.net/questions/394527
-/
namespace OMA.S_mo_394527
open CategoryTheory
abbrev C := Set (Fin 3)
def A (s : C) := (∃ i, s = {i}) ∨ s = {0,1}
structure Weight where
  J : Type
  [cat : SmallCategory J]
  W : Jᵒᵖ ⥤ Type
instance (w : Weight) : SmallCategory w.J := w.cat
structure Diagram (w : Weight) where
  obj : w.J → C
  mono : ∀ {i j}, (i ⟶ j) → obj i ⊆ obj j
/-- The weighted colimit in a powerset is the union over the support of the weight. -/
def col (w : Weight) (d : Diagram w) : C := {x | ∃ i, Nonempty (w.W.obj (.op i)) ∧ x ∈ d.obj i}
/-- Necessary surjectivity of the comparison at each generator: every arrow into the join must have a representative in the coend. -/
def Surj (w : Weight) (d : Diagram w) := ∀ a, A a → a ⊆ col w d → ∃ i, Nonempty (w.W.obj (.op i)) ∧ a ⊆ d.obj i

theorem main : (∀ s t : C, (∀ a, A a → a ⊆ s → a ⊆ t) ↔ s ⊆ t) ∧
  ¬ ∃ Φ : Set Weight, (∀ w ∈ Φ, ∀ d : Diagram w, Surj w d) ∧
    (∀ B : Set C, (∀ a, A a → a ∈ B) → (∀ w ∈ Φ, ∀ d : Diagram w, (∀ i, d.obj i ∈ B) → col w d ∈ B) → ∀ s, s ∈ B) := by sorry
end OMA.S_mo_394527
