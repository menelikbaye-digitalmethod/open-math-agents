import Mathlib

/-!
# Set images and the adjoints of sheaf inverse image

Source: https://mathoverflow.net/questions/154699

On discrete spaces, sheaves of sets are families, and inverse image is
reindexing. Reindexing has the fiberwise disjoint union as left adjoint and the
fiberwise product as right adjoint. Passing to the sets where these families
are inhabited gives ordinary image and the universal fiber image, respectively.
On general spaces the right adjoint on open sets takes the interior of the
universal fiber image, and for open maps the left adjoint takes ordinary image.
-/

namespace OMA.S_mo_154699

universe u v w

def fiberSum {X : Type u} {Y : Type v} (f : X → Y)
    (F : X → Type w) (y : Y) : Type (max u w) :=
  Σ x : {x : X // f x = y}, F x.val

def fiberProduct {X : Type u} {Y : Type v} (f : X → Y)
    (F : X → Type w) (y : Y) : Type (max u w) :=
  ∀ x : {x : X // f x = y}, F x.val

theorem main : ∀ {X : Type u} {Y : Type v} (f : X → Y),
    (∀ (F : X → Type w) (G : Y → Type (max u w)),
      Nonempty ((∀ y, fiberSum f F y → G y) ≃ (∀ x, F x → G (f x))) ∧
      Nonempty ((∀ x, G (f x) → F x) ≃ (∀ y, G y → fiberProduct f F y))) ∧
    (∀ F : X → Type w,
      {y | Nonempty (fiberSum f F y)} = f '' {x | Nonempty (F x)} ∧
      {y | Nonempty (fiberProduct f F y)} = {y | ∀ x, f x = y → Nonempty (F x)}) ∧
    (∀ [TopologicalSpace X] [TopologicalSpace Y], Continuous f →
      ∀ U : TopologicalSpace.Opens X, ∀ V : TopologicalSpace.Opens Y,
        (f ⁻¹' (V : Set Y) ⊆ (U : Set X) ↔
          (V : Set Y) ⊆ interior {y | ∀ x, f x = y → x ∈ (U : Set X)}) ∧
        (IsOpenMap f → IsOpen (f '' (U : Set X)) ∧
          (f '' (U : Set X) ⊆ (V : Set Y) ↔
            (U : Set X) ⊆ f ⁻¹' (V : Set Y)))) := by
  sorry

end OMA.S_mo_154699
