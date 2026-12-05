import Mathlib

/-!
# A strict variant of the Dedekind-MacNeille completion of the 4-element Boolean algebra

Source: https://mathoverflow.net/questions/442447
Credit: @zarnab222-dev

For a poset P let X^Up be the set of all strict upper bounds of X and Y^Down the set of all strict lower
bounds of Y, and let P-bar be the system of lower subsets I of P with I = (I^Up)^Down. The source asserts:
for the 4-element Boolean algebra 2^2, P-bar is a 3-element chain (its figure lists {0}, {0,a,b}, 2^2).
This states that assertion, with 2^2 modelled as the subsets of a 2-element set ordered by inclusion.
Convention: order ideals are taken nonempty, as in the source's figure (the empty set also satisfies
I = (I^Up)^Down, since the empty set has every element as a strict upper bound, and the figure omits it).
A 3-element chain means: exactly three such ideals, any two comparable under inclusion.
-/

namespace OMA.S_mo_442447

/-- The 4-element Boolean algebra 2^2, as the subsets of a 2-element set under inclusion. -/
abbrev P := Finset (Fin 2)

/-- All strict upper bounds of X. -/
def upS (X : Finset P) : Finset P := Finset.univ.filter (fun u => ∀ x ∈ X, x ⊂ u)

/-- All strict lower bounds of Y. -/
def downS (Y : Finset P) : Finset P := Finset.univ.filter (fun l => ∀ y ∈ Y, l ⊂ y)

/-- I is a lower subset of P. -/
def IsLower (I : Finset P) : Prop := ∀ x ∈ I, ∀ y : P, y ⊆ x → y ∈ I

instance (I : Finset P) : Decidable (IsLower I) := by unfold IsLower; infer_instance

/-- P-bar: the nonempty lower subsets I with I = (I^Up)^Down. -/
def Pbar : Finset (Finset P) :=
  Finset.univ.filter (fun I => I.Nonempty ∧ IsLower I ∧ downS (upS I) = I)

theorem main : Pbar.card = 3 ∧ ∀ I ∈ Pbar, ∀ J ∈ Pbar, I ⊆ J ∨ J ⊆ I := by
  sorry

end OMA.S_mo_442447
