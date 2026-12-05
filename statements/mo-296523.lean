import Mathlib
/-! # Substructural shuffling: modal collapse
https://mathoverflow.net/questions/296523
-/
namespace OMA.S_mo_296523
inductive F where
| atom : ℕ → F
| bot : F
| imp : F → F → F
| circ : F → F
| disj : F → F → F
open F
abbrev neg (a : F) := imp a bot
abbrev C := Multiset F
/-- Classical contexts: commas on the right are multiplicative disjunction; EM has A and its linear negation on the right. -/
inductive M : C → C → Prop where
| id (a) : M {a} {a}
| cut {g d h e : C} {b} : M g (b ::ₘ d) → M (b ::ₘ h) e → M (g+h) (e+d)
| il {g d h e : C} {a b} : M g (a ::ₘ d) → M (b ::ₘ h) e → M (imp a b ::ₘ (g+h)) (d+e)
| ir {a b g d} : M (a ::ₘ g) (b ::ₘ d) → M g (imp a b ::ₘ d)
| mr {a g d} : M g (a ::ₘ d) → M g (circ a ::ₘ d)
| ml {a b g d} : M (a ::ₘ g) (circ b ::ₘ d) → M (circ a ::ₘ g) (circ b ::ₘ d)
| em (a) : M 0 (a ::ₘ {neg a})
| nb : M 0 {neg (circ bot)}
| br {g d} : M g d → M g (bot ::ₘ d)
| bl : M {bot} 0
/-- Single conclusion calculus, with primitive implication and ordinary disjunctive excluded middle. -/
inductive S : C → F → Prop where
| id (a) : S {a} a
| cut {g b h c} : S g b → S (b ::ₘ h) c → S (g+h) c
| il {d a b g c} : S d a → S (b ::ₘ g) c → S (imp a b ::ₘ (g+d)) c
| ir {a g b} : S (a ::ₘ g) b → S g (imp a b)
| mr {g a} : S g a → S g (circ a)
| ml {a g b} : S (a ::ₘ g) (circ b) → S (circ a ::ₘ g) (circ b)
| em (a) : S 0 (disj a (neg a))
| nb : S 0 (neg (circ bot))
| dl {a g c b} : S (a ::ₘ g) c → S (b ::ₘ g) c → S (disj a b ::ₘ g) c
| dr₁ {g a b} : S g a → S g (disj a b)
| dr₂ {g a b} : S g b → S g (disj a b)
| bl {g c} : S (bot ::ₘ g) c

theorem main : (∀ a, M 0 {imp (circ a) a} ∧ M 0 {imp a (circ a)}) ∧
  (∀ a, S 0 (imp a (circ a))) ∧ ¬ (∀ a, S 0 (imp (circ a) a)) := by sorry
end OMA.S_mo_296523
