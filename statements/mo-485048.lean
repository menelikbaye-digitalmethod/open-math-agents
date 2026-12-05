import Mathlib

/-! # What is the "normal form" of a Π₁¹ sentence in a finite language for a suitable ordinal, according to Richter and Aczel?
https://mathoverflow.net/questions/485048 -/

namespace OMA.S_mo_485048

inductive Atom (k : ℕ) (arity : Fin k → ℕ) (r : ℕ) (V : Type) where
  | eq : V → V → Atom k arity r V
  | mem : V → V → Atom k arity r V
  | rel : V → V → Atom k arity r V
  | pair : (i : Fin k) → (Fin (arity i) → V) → Atom k arity r V
  | second : (Fin r → V) → Atom k arity r V

inductive QF (A : Type) where
  | bot : QF A
  | atom : A → QF A
  | neg : QF A → QF A
  | conj : QF A → QF A → QF A
  | disj : QF A → QF A → QF A

def QF.val {A : Type} (v : A → Prop) : QF A → Prop
  | .bot => False
  | .atom a => v a
  | .neg q => ¬ q.val v
  | .conj q p => q.val v ∧ p.val v
  | .disj q p => q.val v ∨ p.val v

abbrev Below (α : Ordinal) := {x : Ordinal // x < α}

def Atom.val {α : Ordinal} {k r : ℕ} {arity : Fin k → ℕ} {V : Type}
    (P : (i : Fin k) → (Fin (arity i) → Below α) → Prop)
    (R : Below α → Below α → Prop) (F : (Fin r → Below α) → Prop)
    (s : V → Below α) : Atom k arity r V → Prop
  | .eq x y => s x = s y
  | .mem x y => (s x).val < (s y).val
  | .rel x y => R (s x) (s y)
  | .pair i xs => P i (s ∘ xs)
  | .second xs => F (s ∘ xs)

/-- The proposed form already fails for the elementary first-order sentence
`∃ x ∃ y, R(x,y)`, even allowing arbitrary extra relation symbols. -/
theorem main : ∃ (k r : ℕ) (arity : Fin k → ℕ)
    (P : (α : Ordinal) → (i : Fin k) → (Fin (arity i) → Below α) → Prop)
    (Q : QF (Atom k arity r Unit)),
    ∀ (α : Ordinal),
      (∀ a b : Ordinal, a < α → b < α → a + b < α) →
      ∀ R : Below α → Below α → Prop,
        (∃ a b, R a b) ↔
          ∀ F : (Fin r → Below α) → Prop,
            ∃ ξ : Below α, Q.val (Atom.val (P α) R F (fun _ => ξ)) := by sorry

end OMA.S_mo_485048
