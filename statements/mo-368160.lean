import Mathlib

namespace OMA.S_mo_368160

/-- The algebra homomorphism taking every group basis element to one,
so its value on a group ring element is the sum of its coefficients. -/
noncomputable def augmentation (F G : Type*) [Field F] [Group G] :
    MonoidAlgebra F G →ₐ[F] F :=
  MonoidAlgebra.lift F F G (1 : G →* F)

/-- The subgroup of units with augmentation one. -/
noncomputable def normalizedUnits (F G : Type*) [Field F] [Group G] :
    Subgroup (MonoidAlgebra F G)ˣ :=
  (Units.map (augmentation F G).toMonoidHom).ker

/-- The canonical group basis, as normalized units. -/
noncomputable def basisUnits (F G : Type*) [Field F] [Group G] :
    G →* normalizedUnits F G :=
  (MonoidAlgebra.of F G).toHomUnits.codRestrict _ fun g => by
    apply Units.ext
    exact MonoidAlgebra.lift_of (1 : G →* F) g

/-- Equivalently, the canonical group basis has a normal complement. -/
def HasRetraction (F G : Type*) [Field F] [Group G] : Prop :=
  ∃ f : normalizedUnits F G →* G, ∀ g, f (basisUnits F G g) = g

/-- Is the normal complement property inherited by every subgroup?
An injective group homomorphism presents H as a subgroup of G. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F], Nat.card F = p →
    ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → HasRetraction F G →
    ∀ (H : Type) [Group H] (i : H →* G), Function.Injective i → HasRetraction F H := by
  sorry

end OMA.S_mo_368160
