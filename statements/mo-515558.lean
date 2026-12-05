import Mathlib
/-! # Reversible equational proof certificates
Source: https://mathoverflow.net/questions/515558

An executable equational proof system for arbitrary finitary signatures and axiom
sets. Certificates retain the context and substitution of every rewrite.
Reversal reverses composition order and flips every rewrite direction.
-/
namespace OMA.S_mo_515558
inductive Term (S : Type) (arity : S → Nat) (V : Type) where
  | var : V → Term S arity V
  | app : (f : S) → (Fin (arity f) → Term S arity V) → Term S arity V

def subst {S V : Type} {a : S → Nat} (σ : V → Term S a V) : Term S a V → Term S a V
  | .var v => σ v
  | .app f ts => .app f (fun i => subst σ (ts i))

inductive Context (S : Type) (a : S → Nat) (V : Type) where
  | hole : Context S a V
  | frame : (f : S) → Fin (a f) → (Fin (a f) → Term S a V) → Context S a V → Context S a V

def plug {S V : Type} {a : S → Nat} : Context S a V → Term S a V → Term S a V
  | .hole, t => t
  | .frame f i ts c, t => .app f (fun j => if j = i then plug c t else ts j)

inductive Cert (S : Type) (a : S → Nat) (V : Type) where
  | refl : Term S a V → Cert S a V
  | step : Term S a V → Term S a V → (V → Term S a V) → Context S a V → Bool → Cert S a V
  | chain : Cert S a V → Cert S a V → Cert S a V

def first {S V : Type} {a : S → Nat} : Cert S a V → Term S a V
  | .refl t => t
  | .step l r σ c b => plug c (subst σ (if b then r else l))
  | .chain p _ => first p

def last {S V : Type} {a : S → Nat} : Cert S a V → Term S a V
  | .refl t => t
  | .step l r σ c b => plug c (subst σ (if b then l else r))
  | .chain _ q => last q

def Valid {S V : Type} {a : S → Nat} (A : Set (Term S a V × Term S a V)) : Cert S a V → Prop
  | .refl _ => True
  | .step l r _ _ _ => (l, r) ∈ A
  | .chain p q => Valid A p ∧ Valid A q ∧ last p = first q

def reverse {S V : Type} {a : S → Nat} : Cert S a V → Cert S a V
  | .refl t => .refl t
  | .step l r σ c b => .step l r σ c (!b)
  | .chain p q => .chain (reverse q) (reverse p)

/-- Reversal is an executable involution, exchanging endpoints and preserving validity. -/
theorem main : ∀ (S V : Type) (a : S → Nat)
    (A : Set (Term S a V × Term S a V)) (p : Cert S a V),
    first (reverse p) = last p ∧ last (reverse p) = first p ∧
    reverse (reverse p) = p ∧ (Valid A p → Valid A (reverse p)) := by sorry
end OMA.S_mo_515558
