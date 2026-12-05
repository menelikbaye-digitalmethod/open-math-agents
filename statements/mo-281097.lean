import Mathlib
/-! # What does a parahoric subgroup do under a surjection?
https://mathoverflow.net/questions/281097

Split-torus counterexample in additive coordinates over Q₃. The coordinates of
Q₃ˣ are valuation, residue sign (F₃ˣ ≃ C₂), and log(principal unit)/3 in Z₃.
The unique parahoric of a split torus consists of the valuation-zero points.
-/
namespace OMA.S_mo_281097
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev T := ℤ × ZMod 2 × PadicInt 3
def P : Set T := {x | x.1 = 0}
theorem main : ∃ (f : T × T →+ T) (g : ZMod 2 × ZMod 2 →+ ZMod 2),
    Function.Surjective f ∧ Function.Surjective g ∧ f '' (P ×ˢ P) ≠ P := by sorry
end OMA.S_mo_281097
