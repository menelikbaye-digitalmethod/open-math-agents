import Mathlib

/-! Source: https://mathoverflow.net/questions/132793 -/

namespace OMA.S_mo_132793

abbrev Grammar (α : Type*) := Set (List α × List α)

abbrev ClosedLanguage (α : Type*) :=
  {R : Set (List α × List α) // (∀ x, (x, x) ∈ R) ∧
    (∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R) ∧
    ∀ x y, (x, y) ∈ R → ∀ p q, (p ++ x ++ q, p ++ y ++ q) ∈ R}

def rewrite {α : Type*} (G : Grammar α) (x y : List α) : Prop :=
  ∃ l r p q : List α, (l, r) ∈ G ∧ x = p ++ l ++ q ∧ y = p ++ r ++ q

def soundRule {α : Type*} (L : Set (List α)) (rule : List α × List α) : Prop :=
  ∀ p q, p ++ rule.1 ++ q ∈ L → p ++ rule.2 ++ q ∈ L

def models {α : Type*} (G : Grammar α) : Set (Set (List α)) :=
  {L | ∀ rule ∈ G, soundRule L rule}

def theory {α : Type*} (S : Set (Set (List α))) : Grammar α :=
  {rule | ∀ L ∈ S, soundRule L rule}

/-- Contextual rewrite grammars generate languages from every start word at once. Generation is left adjoint to forgetting closure under composition and insertion into a context. -/
theorem main : ∀ (α : Type*),
  ∃ generate : Grammar α → ClosedLanguage α,
    (∀ (G : Grammar α) (x y : List α),
      (x, y) ∈ (generate G).val ↔ Relation.ReflTransGen (rewrite G) x y) ∧
    GaloisConnection generate (fun L => L.val) ∧
    GaloisConnection
      (fun G : Grammar α => (OrderDual.toDual (models G) : (Set (Set (List α)))ᵒᵈ))
      (fun S => theory (OrderDual.ofDual S)) := by sorry

end OMA.S_mo_132793
