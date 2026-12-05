import Mathlib

/-!
# Factoring a function from a finite set to itself

Source: https://mathoverflow.net/questions/408116
Credit: @yhay81

For a finite set `S` and `f : S → S`, the question asks for a nice expression for the number of
pairs `g, h : S → S` with `f = g ∘ h`. In the comments the asker states two precise facts about
this number, and they are stated here:

* if the partition of `S` into `f₁`-fibers refines the partition into `f₂`-fibers (that is,
  `f₁ x = f₁ y` implies `f₂ x = f₂ y`), then `f₂` has at least as many factorizations as `f₁`;
* in particular the constant maps are maximal: no map has more factorizations than a constant
  map.

Not stated here: the request for a closed formula or bijection, and the sum over Stirling
numbers given in the other comment for constant maps.
-/

namespace OMA.S_mo_408116

/-- The number of factorizations `f = g ∘ h` with `g, h : S → S`. -/
noncomputable def numFact {S : Type} (f : S → S) : ℕ :=
  Nat.card {p : (S → S) × (S → S) // p.1 ∘ p.2 = f}

theorem main :
    (∀ (S : Type) [Finite S] (f₁ f₂ : S → S),
      (∀ x y, f₁ x = f₁ y → f₂ x = f₂ y) → numFact f₁ ≤ numFact f₂) ∧
    (∀ (S : Type) [Finite S] (f : S → S) (c : S), numFact f ≤ numFact (fun _ : S => c)) := by
  sorry

end OMA.S_mo_408116
