import Mathlib
/-! # Can we paraphrase constructible sets as object predicates?
https://mathoverflow.net/questions/510870

We take the specified well-founded relation literally (non-strict inclusion).
The obstruction is already at the level of orders: an object satisfying `ord`
cannot represent even a nonzero ordinal by its extension.
-/
namespace OMA.S_mo_510870
universe u
def Sub {D : Type u} (app : D → D → Prop) (q p : D) := ∀ x, app q x → app p x
def OrdObj {D : Type u} (app : D → D → Prop) (a : D) : Prop :=
  (∀ b, app a b → Sub app b a ∧ ¬ Sub app a b) ∧
  WellFounded (fun b c : {b // app a b} => Sub app b.val c.val)

theorem main : ∀ (D : Type u) (app : D → D → Prop) (ξ : D → D),
    (∀ a, OrdObj app a ↔ ¬ ∃ b, app a b) ∧
    ((∀ p, OrdObj app (ξ p)) → ∀ p b, ¬ app (ξ p) b) := by sorry
end OMA.S_mo_510870
