import Mathlib
/-! # Existence of a construction in Universal Algebra: infinite trees
https://mathoverflow.net/questions/158709

Counterexample signature: three unary symbols, no constants. Trees are infinite
words. A term in n variables consists of a finite word and a terminal variable.
The algebra on ℕ interprets each letter as addition by its weight.
-/
namespace OMA.S_mo_158709
inductive Letter | a | b | p deriving DecidableEq
abbrev Tree := ℕ → Letter
def weight : Letter → ℕ | .a | .b => 1 | .p => 2
def cost (w : List Letter) := (w.map weight).sum
abbrev Term (n : ℕ) := List Letter × Fin n
def plug {n} (u : Term n) (s : Fin n → Tree) : Tree := fun i =>
  if h : i < u.1.length then u.1[i] else s u.2 (i-u.1.length)
def value {n} (u : Term n) (v : Fin n → ℕ) := cost u.1 + v u.2
def Admissible (R : Tree → Tree → Prop) := Equivalence R ∧ ∀ x y, R x y →
  ∃ (n : ℕ) (u v : Term n) (s t : Fin n → Tree), u.1 ≠ [] ∧ v.1 ≠ [] ∧
    x = plug u s ∧ y = plug v t ∧ (∀ z, value u z = value v z) ∧ ∀ i, R (s i) (t i)
theorem main : ¬ ∃ G, Admissible G ∧ ∀ R, Admissible R → ∀ x y, R x y → G x y := by sorry
end OMA.S_mo_158709
