import Mathlib

/-!
# Natural models of finite graphs
Source: Hans-Peter Stricker, *Natural models of graphs?*, MathOverflow 11647
(2010-01-13), https://mathoverflow.net/questions/11647 (CC BY-SA).
Formalization: AndrewG179.

For the three numbered questions take true arithmetic on the ordered naturals.
We give witnesses in a smaller, explicitly equality-free formula language:
its only atoms are strict upper bounds by numerals. Such a formula is
T-natural under the posted syntactic definition (it is equivalent to itself).
No classification under alternative meanings of “natural” is asserted.
-/
namespace OMA.S_mo_11647

inductive Formula (V : Type) where
  | falsum : Formula V
  | ltNum : V → ℕ → Formula V
  | neg : Formula V → Formula V
  | conj : Formula V → Formula V → Formula V
  | disj : Formula V → Formula V → Formula V

def Formula.Holds {V : Type} (a : V → ℕ) : Formula V → Prop
  | .falsum => False
  | .ltNum v n => a v < n
  | .neg p => ¬ p.Holds a
  | .conj p q => p.Holds a ∧ q.Holds a
  | .disj p q => p.Holds a ∨ q.Holds a

def one (x : ℕ) : Unit → ℕ := fun _ => x

def two (x y : ℕ) : Bool → ℕ
  | false => x
  | true => y

/-- Any finite graph admits a labeling by `Fin n`; allowing every binary
relation here also allows directed edges and loops. -/
theorem main :
    (∀ A : Finset ℕ, ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A) ∧
    (∀ E : Finset (ℕ × ℕ), ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x,y) ∈ E) ∧
    (∀ (n : ℕ) (R : Fin n → Fin n → Prop), ∃ (p : Formula Unit) (q : Formula Bool),
      (∀ x, p.Holds (one x) ↔ x < n) ∧
      ∀ i j : Fin n, q.Holds (two i.val j.val) ↔ R i j) := by
  sorry

end OMA.S_mo_11647
