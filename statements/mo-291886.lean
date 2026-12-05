import Mathlib

namespace OMA.S_mo_291886

/-- A covering of simple graphs is surjective and maps each neighbor set
bijectively onto the neighbor set of its image. -/
def IsCover {U V : Type} (G : SimpleGraph U) (C : SimpleGraph V) (f : U → V) : Prop :=
  Function.Surjective f ∧
    (∀ a b, G.Adj a b → C.Adj (f a) (f b)) ∧
    ∀ a y, C.Adj (f a) y →
      ∃ w, G.Adj a w ∧ f w = y ∧ ∀ t, G.Adj a t → f t = y → t = w

def quotientAdj {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (x y : Fin n) : Prop :=
  ∃ a b, G.Adj a b ∧ f a = x ∧ f b = y

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin n)
    (x y : Fin n) : Decidable (quotientAdj G f x y) :=
  inferInstanceAs (Decidable (∃ a b, G.Adj a b ∧ f a = x ∧ f b = y))

/-- Enumerate labelings and check the neighbor bijections against the adjacency
relation induced by each labeling. Only labelings that collapse vertices qualify. -/
def coveringLabelings {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n → Fin n) :=
  Finset.univ.filter fun f =>
    (∃ a b, a ≠ b ∧ f a = f b) ∧
    (∀ a b, G.Adj a b → f a ≠ f b) ∧
    ∀ a y, quotientAdj G f (f a) y →
      ∃ w, G.Adj a w ∧ f w = y ∧ ∀ t, G.Adj a t → f t = y → t = w

/-- The finite search detects a nontrivial covering. Every returned labeling
gives the covering map onto its image with the induced quotient adjacency. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f) ∧
    ((coveringLabelings G).Nonempty ↔
      ∃ (V : Type) (C : SimpleGraph V) (f : Fin n → V),
        IsCover G C f ∧ ¬ Function.Injective f) := by
  sorry

end OMA.S_mo_291886
