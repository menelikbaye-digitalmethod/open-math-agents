import Mathlib

/-!
# Commuting pairs in finite monoids

Source: https://mathoverflow.net/questions/404249
Credit: @anthoctz

In a finite group `G` the number of ordered commuting pairs is `|G|` times the number of
conjugacy classes, so it is a multiple of `|G|`. The question asks whether this generalizes to
finite monoids, in particular to the monoid of all `2 × 2` matrices over a finite field and to
the monoid of all self-maps of a finite set.

Answer: no relation of the form (number of commuting pairs) = `|M|` · (number of classes) can
hold for these monoids, whatever notion of class is used, because the number of commuting
pairs is not a multiple of `|M|`. The monoid of all `2 × 2` matrices over `𝔽₂` has 16 elements
and 88 commuting pairs; the monoid of all self-maps of a 2-element set has 4 elements and
10 commuting pairs; for a 3-element set there are 27 maps and 141 commuting pairs.
-/

namespace OMA.S_mo_404249

/-- The number of ordered pairs `(a, b)` of elements of a finite monoid with `a * b = b * a`. -/
def commutingPairs (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] : ℕ :=
  (Finset.univ.filter fun p : M × M => p.1 * p.2 = p.2 * p.1).card

instance (n : ℕ) : Fintype (Function.End (Fin n)) := inferInstanceAs (Fintype (Fin n → Fin n))

instance (n : ℕ) : DecidableEq (Function.End (Fin n)) :=
  inferInstanceAs (DecidableEq (Fin n → Fin n))

theorem main :
    Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 ∧
      commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 88 ∧
      ¬ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∣
        commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
    Fintype.card (Function.End (Fin 2)) = 4 ∧ commutingPairs (Function.End (Fin 2)) = 10 ∧
      ¬ Fintype.card (Function.End (Fin 2)) ∣ commutingPairs (Function.End (Fin 2)) ∧
    Fintype.card (Function.End (Fin 3)) = 27 ∧ commutingPairs (Function.End (Fin 3)) = 141 ∧
      ¬ Fintype.card (Function.End (Fin 3)) ∣ commutingPairs (Function.End (Fin 3)) := by
  sorry

end OMA.S_mo_404249
