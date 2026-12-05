import Mathlib
/-! # Generic objects characterized by objects in the ground model
https://mathoverflow.net/questions/481612

Example: a ccc-name for a cofinal branch through an Aronszajn tree versus a pruned Suslin subtree. We use a relational forcing name: `R p t` asserts membership of `t` in the branch at condition `p`. Membership persists under strengthening, is closed under predecessors, is consistent at each condition, and each level is met densely. Thus the union of the approximations along a generic filter is a cofinal branch. -/
namespace OMA.S_mo_481612
abbrev Level := {a : Ordinal.{0} // a < Ordinal.omega 1}
def Comp {T : Type} [PartialOrder T] (x y : T) := x ≤ y ∨ y ≤ x
def CCC (P : Type) [PartialOrder P] := ∀ A : Set P, A.Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q) → A.Countable

theorem main : ∀ (T : Type) [PartialOrder T] (h : T → Level), StrictMono h →
 (∀ x a, a ≤ h x → ∃! y, y ≤ x ∧ h y = a) →
 (∀ x y z : T, x ≤ z → y ≤ z → Comp x y) →
 (∀ a, (∃ x, h x = a) ∧ {x | h x = a}.Countable) →
 (∀ C : Set T, C.Pairwise Comp → C.Countable) →
 ((∃ (P : Type) (_ : PartialOrder P), Nonempty P ∧ CCC P ∧ ∃ R : P → T → Prop,
 (∀ p q t, q ≤ p → R p t → R q t) ∧
 (∀ p t u, u ≤ t → R p t → R p u) ∧
 (∀ p t u, R p t → R p u → Comp t u) ∧
 (∀ p a, ∃ q t, q ≤ p ∧ h t = a ∧ R q t)) ↔
 ∃ S : Set T, S.Nonempty ∧ (∀ t ∈ S, ∀ u ≤ t, u ∈ S) ∧
 (∀ t ∈ S, ∀ a, h t ≤ a → ∃ u ∈ S, t ≤ u ∧ h u = a) ∧
 (∀ A ⊆ S, A.Pairwise (fun x y => ¬ Comp x y) → A.Countable)) := by sorry
end OMA.S_mo_481612
