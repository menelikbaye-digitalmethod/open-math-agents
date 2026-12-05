import Mathlib
/-!
# What is the image of -1 by the local reciprocity map?
Source: https://mathoverflow.net/questions/316621

We use the standard local Kronecker–Weber description of the abelian Weil group as input: the integer Frobenius exponent on the unramified tower and the p-adic cyclotomic character (the exponent of the action on all p-power roots) jointly separate its elements. No compatibility formula between reciprocity and either character is assumed.
-/
namespace OMA.S_mo_316621

theorem main : ∀ (p : ℕ) [Fact p.Prime] (Wab : Type*) [CommGroup Wab]
    (rec : (ℚ_[p])ˣ ≃* Wab)
    (frob : Wab →* Multiplicative ℤ) (cycl : Wab →* (ℤ_[p])ˣ),
    Function.Injective (fun w => (frob w, cycl w)) →
    ∀ w, w = rec (-1) ↔ frob w = 1 ∧ cycl w = -1 := by sorry
end OMA.S_mo_316621
