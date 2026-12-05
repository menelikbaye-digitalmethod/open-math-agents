import Mathlib
/-! # Since an inconsistent system can prove its own consistency...
https://mathoverflow.net/questions/127241

Abstract second incompleteness theorem. `P` denotes theoremhood, `box` the
internal provability predicate, `bot` a contradiction, and `arr` implication.
We state the logical rules, Hilbert–Bernays–Löb derivability conditions, and
the instance of diagonalization for “I am not provable” explicitly. These are
the proof-theoretic hypotheses on the system, not a claim about arbitrary
formal systems. Its standard consistency sentence is `arr (box bot) bot`.
-/
namespace OMA.S_mo_127241
theorem main : ∀ (F : Type*) (P : F → Prop) (arr : F → F → F) (bot : F) (box : F → F),
  (∀ a b, P (arr a b) → P a → P b) →
  (∀ a b, P (arr a (arr b a))) →
  (∀ a b c, P (arr (arr a (arr b c)) (arr (arr a b) (arr a c)))) →
  (∀ a, P (arr bot a)) →
  (∀ a, P a → P (box a)) →
  (∀ a b, P (arr (box (arr a b)) (arr (box a) (box b)))) →
  (∀ a, P (arr (box a) (box (box a)))) →
  (∃ g, P (arr g (arr (box g) bot)) ∧ P (arr (arr (box g) bot) g)) →
  (P (arr (box bot) bot) ↔ P bot) := by sorry
end OMA.S_mo_127241
