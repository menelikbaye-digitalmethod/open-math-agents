import Mathlib
/-! # Axiomatization of first order logic (finitely many variables)
https://mathoverflow.net/questions/137843

A ground tableau calculus with Skolem labels. Labels are proof annotations, not
additional variables of the object language. Its final propositional test is a
finite truth-table test on the atoms occurring in the certificate.
-/
namespace OMA.S_mo_137843
inductive F (n : ℕ) where
| rel (x y : Fin n)
| bot
| imp (a b : F n)
| all (x : Fin n) (a : F n)

def Holds {n : ℕ} {D : Type} (r : D → D → Prop) (e : Fin n → D) : F n → Prop
| .rel x y => r (e x) (e y)
| .bot => False
| .imp a b => Holds r e a → Holds r e b
| .all x a => ∀ d, Holds r (Function.update e x d) a

inductive Label (n : ℕ) where
| init (i : Fin n)
| wit (x : Fin n) (a : F n) (e : Fin n → Label n)

inductive Atom (n : ℕ) where
| edge (s t : Label n)
| box (x : Fin n) (a : F n) (e : Fin n → Label n)

inductive P (n : ℕ) where
| atom (t : Atom n)
| bot
| imp (a b : P n)

def Val {n} (v : Atom n → Bool) : P n → Prop
| .atom t => v t = true
| .bot => False
| .imp a b => Val v a → Val v b

def ground {n} (e : Fin n → Label n) : F n → P n
| .rel x y => .atom (.edge (e x) (e y))
| .bot => .bot
| .imp a b => .imp (ground e a) (ground e b)
| .all x a => .atom (.box x a e)

inductive Rule {n : ℕ} (Γ : Set (F n)) : P n → Prop where
| hyp {a} : a ∈ Γ → Rule Γ (ground Label.init a)
| spec (e : Fin n → Label n) (x) (a) (t) : Rule Γ (.imp (ground e (.all x a)) (ground (Function.update e x t) a))
| witness (e : Fin n → Label n) (x) (a) : Rule Γ (.imp (ground (Function.update e x (.wit x a e)) a) (ground e (.all x a)))

def Derives {n} (Γ : Set (F n)) (a : F n) := ∃ l : List (P n), (∀ p ∈ l, Rule Γ p) ∧ ∀ v, (∀ p ∈ l, Val v p) → Val v (ground Label.init a)

def Entails {n} (Γ : Set (F n)) (a : F n) := ∀ (D : Type) (_ : Nonempty D) (r : D → D → Prop) (e : Fin n → D), (∀ b ∈ Γ, Holds r e b) → Holds r e a

theorem main : ∀ n : ℕ, 0 < n → ∀ (Γ : Set (F n)) (a : F n), (Derives Γ a ↔ Entails Γ a) ∧ (∀ b, Derives (insert a Γ) b ↔ Derives Γ (.imp a b)) := by sorry
end OMA.S_mo_137843
