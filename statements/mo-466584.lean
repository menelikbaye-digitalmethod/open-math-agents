import Mathlib
/-! # Normal form of read-once Boolean expressions
https://mathoverflow.net/questions/466584
A right spine of equal connectives encodes a variadic connective. -/
namespace OMA.S_mo_466584
inductive E (X : Type) where
| c (b : Bool) | v (x : X) | neg (a : E X) | op (k : Bool) (a b : E X)
variable {X : Type}
def E.ev {A : Type} [BooleanAlgebra A] (f : X → A) : E X → A
| .c b => if b then ⊤ else ⊥
| .v x => f x
| .neg a => (a.ev f)ᶜ
| .op k a b => if k then a.ev f ⊓ b.ev f else a.ev f ⊔ b.ev f
def E.num [DecidableEq X] (x : X) : E X → Nat
| .c _ => 0 | .v y => if x = y then 1 else 0 | .neg a => a.num x | .op _ a b => a.num x + b.num x
def E.arg (k : Bool) : E X → Prop
| .c _ => False | .op j _ _ => j ≠ k | _ => True
def E.live : E X → Prop
| .c _ => False | _ => True
def E.good : E X → Prop
| .c _ | .v _ | .neg (.v _) => True
| .neg _ => False
| .op k a b => a.good ∧ b.good ∧ a.arg k ∧ b.live
theorem main : ∃ normalize : {X : Type} → E X → E X, ∀ {X : Type} (t : E X), (normalize t).good ∧ (∀ {A : Type} [BooleanAlgebra A] (f : X → A), (normalize t).ev f = t.ev f) ∧ (∀ [DecidableEq X] (x : X), (normalize t).num x ≤ t.num x) := by sorry
end OMA.S_mo_466584
