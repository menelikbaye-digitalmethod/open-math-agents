import Mathlib

namespace OMA.S_mo_334984

theorem main :
    ∀ (F : Type*) [Field F] [Fintype F] (E : WeierstrassCurve.Affine F) [E.IsElliptic]
      (A : ValuationSubring E.FunctionField) [IsDiscreteValuationRing A]
      [Algebra F A] [IsScalarTower F A E.FunctionField],
      let κ := IsLocalRing.ResidueField A
      ∀ (n : ℕ), 1 < n → Module.finrank F κ = n →
      ∀ f g : A,
        (A.valuation (f.val - g.val) < 1 ↔ IsLocalRing.residue A f = IsLocalRing.residue A g) ∧
        (IsLocalRing.residue A f = IsLocalRing.residue A g ↔
          ∀ σ : κ →ₐ[F] AlgebraicClosure F, σ (IsLocalRing.residue A f) =
            σ (IsLocalRing.residue A g)) := by sorry

end OMA.S_mo_334984
