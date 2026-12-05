import Mathlib

/-! Source: https://mathoverflow.net/questions/245405 -/

namespace OMA.S_mo_245405

/-- Shuffling singletons obstructs the list unit law, while forgetting order gives the multiset monad. -/
theorem main : (¬ ∃ join : List (List Bool) → List (List Bool),
    (∀ xss ys : List Bool, ys ∈ join (xss.map fun x => [x]) ↔ ys.Perm xss) ∧
    ∀ xs, join (xs.map fun x => [x]) = [xs]) ∧
  (∀ (α β γ : Type) (s : Multiset α) (a : α) (f : α → Multiset β) (g : β → Multiset γ),
    ({a} : Multiset α).bind f = f a ∧
    (s.bind fun x => ({x} : Multiset α)) = s ∧
    (s.bind f).bind g = s.bind (fun x => (f x).bind g)) := by sorry

end OMA.S_mo_245405
