import Mathlib
/-! # Are there algebraic first order theories of large cardinal consistency strength?
https://mathoverflow.net/questions/228113

Uniform interpretation of arbitrary membership theories in pointed semigroups.
Use de Bruijn syntax, falsity, implication and universal quantification as primitives.
-/
namespace OMA.S_mo_228113
inductive F (atom : Nat → Type) : Nat → Type where
| a {n} : atom n → F atom n
| bot {n} : F atom n
| imp {n} : F atom n → F atom n → F atom n
| all {n} : F atom (n+1) → F atom n

def Holds {A : Nat → Type} {X : Type} (I : ∀ {n}, A n → (Fin n → X) → Prop) : {n : Nat} → F A n → (Fin n → X) → Prop
| _, .a p, v => I p v
| _, .bot, _ => False
| _, .imp p q, v => Holds I p v → Holds I q v
| _, .all p, v => ∀ x, Holds I p (Fin.cons x v)

inductive MemAt (n : Nat) where
| eq (i j : Fin n)
| mem (i j : Fin n)

def mi {X : Type} (r : X → X → Prop) {n} : MemAt n → (Fin n → X) → Prop
| .eq i j, v => v i = v j
| .mem i j, v => r (v i) (v j)

inductive SAt (n : Nat) where
| eq (i j : Fin n)
| prodE (i j : Fin n)
| test (i : Fin n)

def si {S : Type} [Semigroup S] (t e : S) {n} : SAt n → (Fin n → S) → Prop
| .eq i j, v => v i = v j
| .prodE i j, v => v i * v j = e
| .test i, v => v i * t = e

def tr : {n : Nat} → F MemAt n → F SAt n
| _, .a (.eq i j) => .a (.eq i j)
| _, .a (.mem i j) => .a (.prodE i j)
| _, .bot => .bot
| _, .imp p q => .imp (tr p) (tr q)
| _, .all p => .all (.imp (.a (.test 0)) (tr p))

/-- Uniform equisatisfiability, preserving finite axiomatizations: one can take
as input a finite membership-only axiom system for NBG together with a
large-cardinal sentence about its sets. The target adds only associativity
and the nonemptiness of the interpreted domain to the translated axioms. -/
theorem main : ∀ T : Set (F MemAt 0),
 (∃ (X : Type) (_ : Nonempty X) (r : X → X → Prop), ∀ p ∈ T, Holds (mi r) p Fin.elim0) ↔
 (∃ (S : Type) (_ : Semigroup S) (t e : S), (∃ x : S, x*t=e) ∧ ∀ p ∈ T, Holds (si t e) (tr p) Fin.elim0) := by sorry
end OMA.S_mo_228113
