import Mathlib

/-!
# Rationalization of finitely generated projective integral group-ring modules

Source: https://mathoverflow.net/questions/237783

Let `G` be a finite group and `P` a finitely generated projective `ℤ[G]`-module. Then `ℚ ⊗[ℤ] P`
is a free `ℚ[G]`-module (Swan 1959, Theorem 3).
-/

namespace OMA.S_mo_237783

open TensorProduct

/-- The canonical `ℚ`-linear representation of `G` on `ℚ ⊗[ℤ] P` induced by a `ℤ[G]`-module
structure on `P`. -/
noncomputable def rationalRep (G : Type*) [Group G] (P : Type*) [AddCommGroup P]
    [Module (MonoidAlgebra ℤ G) P] : Representation ℚ G (ℚ ⊗[ℤ] P) where
  toFun g := LinearMap.baseChange ℚ
    (AddMonoidHom.toIntLinearMap
      { toFun := fun p => (MonoidAlgebra.of ℤ G g : MonoidAlgebra ℤ G) • p
        map_zero' := smul_zero _
        map_add' := fun x y => smul_add _ x y })
  map_one' := by
    ext p
    simp [← MonoidAlgebra.one_def]
  map_mul' g h := by
    ext p
    simp
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

/-- **Swan's Theorem**: If `G` is a finite group and `P` is a finitely generated projective
`ℤ[G]`-module, then `ℚ ⊗[ℤ] P` is a free `ℚ[G]`-module. -/
theorem main :
    ∀ (G : Type*) [Group G] [Fintype G] (P : Type*) [AddCommGroup P]
      [Module (MonoidAlgebra ℤ G) P] [Module.Finite (MonoidAlgebra ℤ G) P]
      [Module.Projective (MonoidAlgebra ℤ G) P],
      Module.Free (MonoidAlgebra ℚ G) (rationalRep G P).asModule := by
  sorry

end OMA.S_mo_237783
