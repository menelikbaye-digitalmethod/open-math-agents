import Mathlib
/-! # Free-forgetful adjunctions and topoi
https://mathoverflow.net/questions/463279

Concrete Set counterexample: actions of the two-element monoid (Bool, &&, true), i.e. sets with an idempotent. A power object of 1 represents invariant subsets. -/
namespace OMA.S_mo_463279
structure Act where
  X : Type
  p : X → X
  idem : ∀ x, p (p x) = p x
abbrev Map (A B : Act) := {f : A.X → B.X // ∀ x, f (A.p x) = B.p (f x)}
def Free (X : Type) : Act := ⟨Bool × X, fun t => (false,t.2), fun _ => rfl⟩
abbrev Sub (A : Act) := {s : Set A.X // ∀ x ∈ s, A.p x ∈ s}
theorem main :
  (∀ X (A : Act), Nonempty (Map (Free X) A ≃ (X → A.X))) ∧
  (∀ X Y : Type, Nonempty (((Free X).X → Y) ≃ (X → Bool → Y))) ∧
  (¬ (∀ A : Act, Nonempty (Unique (Map A (Free Unit))))) ∧
  (∀ Ω : Act, (∀ A : Act, Nonempty (Map A Ω ≃ Sub A)) → ¬ Nonempty (Ω.X ≃ Set Unit)) := by sorry
end OMA.S_mo_463279
