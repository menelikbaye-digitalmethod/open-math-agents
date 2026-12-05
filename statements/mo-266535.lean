import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Representability of the tensor functor with a vector space

Source: https://mathoverflow.net/questions/266535 (infi, 6 Apr 2017).

Let `k` be a field and `V` a vector space over `k`. The functor on commutative `k`-algebras
sending `R` to `V ⊗[k] R` is not representable by a `k`-scheme whenever `V` is
infinite-dimensional over `k`.
-/

namespace OMA.S_mo_266535

open CategoryTheory Opposite AlgebraicGeometry

/-- The functor of commutative `k`-algebras `R ↦ V ⊗[k] R`. -/
noncomputable def tensorFunctor (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    CommAlgCat.{0} k ⥤ Type where
  obj R := TensorProduct k V R
  map f := TypeCat.ofHom (TensorProduct.map LinearMap.id f.hom.toLinearMap)
  map_id _ := by
    ext z
    dsimp
    change TensorProduct.map LinearMap.id LinearMap.id z = z
    simp
  map_comp f g := by
    ext z
    dsimp
    change TensorProduct.map (LinearMap.id ∘ₗ LinearMap.id)
      (g.hom.toLinearMap ∘ₗ f.hom.toLinearMap) z = _
    rw [TensorProduct.map_comp]
    rfl

/-- The functor of `R`-points of a `k`-scheme `(X, s : X ⟶ Spec k)` on commutative `k`-algebras
`R`. -/
noncomputable def kSchemeFunctor (k : Type) [Field k] (X : Scheme.{0})
    (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k))) : CommAlgCat.{0} k ⥤ Type where
  obj R :=
    { f : Scheme.Spec.obj (op (CommRingCat.of R)) ⟶ X //
      f ≫ s = Scheme.Spec.map (CommRingCat.ofHom (algebraMap k R)).op }
  map {R S} φ := TypeCat.ofHom fun f =>
    ⟨Scheme.Spec.map (CommRingCat.ofHom φ.hom.toRingHom).op ≫ f.1, by
      rw [Category.assoc, f.2, ← Scheme.Spec.map_comp, ← op_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext x
      exact φ.hom.commutes x⟩
  map_id _ := by
    ext f
    simp
  map_comp φ ψ := by
    ext f
    dsimp
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

/-- If `V` is an infinite-dimensional vector space over a field `k`, the functor `R ↦ V ⊗[k] R`
is not representable by any `k`-scheme. -/
theorem main :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V],
      ¬ Module.Finite k V →
        ¬ ∃ (X : Scheme.{0}) (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k))),
          Nonempty (kSchemeFunctor k X s ≅ tensorFunctor k V) := by
  sorry

end OMA.S_mo_266535
