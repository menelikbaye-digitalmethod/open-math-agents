import Mathlib
/-! # Is anything known about Δ_n bounding?
https://mathoverflow.net/questions/390130

Use paired prenex normal form: one quantified number codes a block. The
language includes bounded-definable decoding functions. The only arithmetic
properties of coding used below are displayed explicitly. -/
namespace OMA.S_mo_390130
structure Coding (M : Type) [LE M] where
  pair : M → M → M
  left : M → M
  right : M → M
  fst : ∀ a b, left (pair a b) = a
  snd : ∀ a b, right (pair a b) = b
  small : ∀ c, left c ≤ c
inductive Term
| var : ℕ → Term
| zero | one
| add : Term → Term → Term
| mul : Term → Term → Term
| left : Term → Term
| right : Term → Term

def Term.val {M : Type} [Semiring M] [Preorder M] (C : Coding M) (e : ℕ → M) : Term → M
| .var i => e i
| .zero => 0
| .one => 1
| .add a b => a.val C e + b.val C e
| .mul a b => a.val C e * b.val C e
| .left a => C.left (a.val C e)
| .right a => C.right (a.val C e)

def push {M : Type} (a : M) (e : ℕ → M) : ℕ → M
| 0 => a
| i+1 => e i
abbrev Pred (M : Type) := (ℕ → M) → Prop
inductive Bounded {M : Type} [Semiring M] [Preorder M] (C : Coding M) : Pred M → Prop
| eq (s t : Term) : Bounded C (fun e => s.val C e = t.val C e)
| lt (s t : Term) : Bounded C (fun e => s.val C e < t.val C e)
| neg {P} : Bounded C P → Bounded C (fun e => ¬ P e)
| conj {P Q} : Bounded C P → Bounded C Q → Bounded C (fun e => P e ∧ Q e)
| exb (t : Term) {P} : Bounded C P → Bounded C (fun e => ∃ a, a < t.val C e ∧ P (push a e))

def Hier {M : Type} [Semiring M] [Preorder M] (C : Coding M) : ℕ → Bool → Pred M → Prop
| 0, _, P => Bounded C P
| n+1, b, P => ∃ Q, Hier C n (!b) Q ∧ ∃ f : ℕ → Term, ∀ e, P e ↔
    if b then ∃ a, Q (push a (fun i => (f i).val C e)) else ∀ a, Q (push a (fun i => (f i).val C e))

def Bounds {M : Type} [LT M] (K : Pred M → Prop) := ∀ P, K P → ∀ e u,
  (∀ x < u, ∃ y, P (push y (push x e))) → ∃ v, ∀ x < u, ∃ y < v, P (push y (push x e))

theorem main : ∀ {M : Type} [Semiring M] [Preorder M] (C : Coding M) (n : ℕ),
    Bounds (fun P => Hier C (n+1) true P ∧ Hier C (n+1) false P) ↔ Bounds (Hier C (n+1) true) := by sorry
end OMA.S_mo_390130
