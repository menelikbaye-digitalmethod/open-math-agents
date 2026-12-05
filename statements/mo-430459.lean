import Mathlib
/-! # The "absolute" version of the Axiom Schema of Replacement in ZFC
https://mathoverflow.net/questions/430459

Named-variable syntax for first-order set theory. Slots 0,1,2 denote output,input,domain; other slots are parameters. -/
namespace OMA.S_mo_430459
inductive F where
| eqv (i j : ℕ) | mem (i j : ℕ) | neg (p : F) | conj (p q : F) | ex (i : ℕ) (p : F)

def Sat {U : Type} (m : U → U → Prop) (v : ℕ → U) : F → Prop
| .eqv i j => v i = v j
| .mem i j => m (v i) (v j)
| .neg p => ¬ Sat m v p
| .conj p q => Sat m v p ∧ Sat m v q
| .ex i p => ∃ z, Sat m (Function.update v i z) p

def Env {U : Type} (v : ℕ → U) (x y : U) := Function.update (Function.update v 1 x) 0 y

def GraphSat {U : Type} (p : F) (m : U → U → Prop) (v : ℕ → U) (x y : U) := Sat m (Env v x y) p

def Instance {U : Type} (p : F) (m : U → U → Prop) := ∀ v : ℕ → U,
  (∀ x, m x (v 2) → ∃! y, GraphSat p m v x y) → ∃ B, ∀ x, m x (v 2) → ∃ y, m y B ∧ GraphSat p m v x y

def Absolute (p : F) := ∀ (U : Type) [Nonempty U] (m : U → U → Prop) (v : ℕ → U) (x : U), ∃! y, GraphSat p m v x y

theorem main : ∀ (U : Type) [Nonempty U] (m : U → U → Prop),
  (∀ p, Absolute p → Instance p m) ↔ (∀ p, Instance p m) := by sorry
end OMA.S_mo_430459
