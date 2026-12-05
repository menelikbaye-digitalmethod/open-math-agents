import Mathlib

/-!
# Can Ext^2(M, R) be non-zero projective?

Source: https://mathoverflow.net/questions/499727 (Auslander-Bridger, Stable Module Theory, p. 145).
Credit: @antigravity

For a two-sided Noetherian ring `R` and a finitely generated left `R`-module `M`, Auslander and
Bridger asked whether `Ext^2_R(M, R)` can be a non-zero projective right `R`-module. They showed
this cannot happen when `R` is commutative. Here `Ext^2_R(M, R)` is formalized as the second
cohomology of `Hom_R(P_•, R)` (equipped with its right `R`-module / `Rᵐᵒᵖ`-module structure)
for a projective resolution `P_•` of `M`, and `main` states the negative universal answer
disproved by non-commutative quiver algebras.
-/

namespace OMA.S_mo_499727

open CategoryTheory

/-- Precomposition by an `R`-linear map induces an `Rᵐᵒᵖ`-linear map on `Hom_R(-, R)`. -/
noncomputable def precompOpp {R : Type} [Ring R] {X Y : ModuleCat R} (f : X ⟶ Y) :
    (Y →ₗ[R] R) →ₗ[Rᵐᵒᵖ] (X →ₗ[R] R) where
  toFun g := g.comp f.hom
  map_add' _ _ := by ext x; simp
  map_smul' r g := by ext x; simp

/-- The second `Ext` group `Ext^2_R(M, R)` computed from a projective resolution `P` of `M`,
as a right `R`-module (`Rᵐᵒᵖ`-module). -/
noncomputable abbrev Ext2 {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (P : ProjectiveResolution (ModuleCat.of R M)) : Type :=
  ↥((LinearMap.ker (precompOpp (P.complex.d 3 2))).map
    (LinearMap.range (precompOpp (P.complex.d 2 1))).mkQ)

/-- Negative universal claim: for every two-sided Noetherian ring `R` and finitely generated
left `R`-module `M`, `Ext^2_R(M, R)` cannot be a non-zero projective right `R`-module. -/
theorem main :
    ∀ (R : Type) [Ring R], IsNoetherianRing R → IsNoetherianRing Rᵐᵒᵖ →
    ∀ (M : Type) [AddCommGroup M] [Module R M], Module.Finite R M →
    ∃ P : ProjectiveResolution (ModuleCat.of R M),
      ¬ (Nontrivial (Ext2 P) ∧ Module.Projective Rᵐᵒᵖ (Ext2 P)) := by
  sorry

end OMA.S_mo_499727
