import Mathlib
/-! # Kernel of the mod 2 Bockstein on the first cohomology group
https://mathoverflow.net/questions/233306

In the natural degree-one UCT coordinates for a path-connected finite CW complex,
the coefficient map is postcomposition with reduction. We use the stated
Bockstein exact sequence and the degree-one cup-square identity.
-/
namespace OMA.S_mo_233306

def red : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem main : ∀ (r : ℕ), 1 ≤ r → ∀ (A H K : Type*) [AddCommGroup A] [Fintype A]
    [AddCommGroup H] [Fintype H] [AddCommGroup K], Odd (Fintype.card A) →
    (H ≃+ ((Fin r → ZMod 2) × A)) →
    ∀ (β : (H →+ ZMod 2) →+ K) (square : (H →+ ZMod 2) → K),
    (∀ x, β x = 0 ↔ ∃ y : H →+ ZMod 4, red.comp y = x) →
    (∀ x, square x = β x) → ∀ x, x ≠ 0 → square x ≠ 0 := by sorry
end OMA.S_mo_233306
