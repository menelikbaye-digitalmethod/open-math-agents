import Mathlib
/-! # Smooth admissible representations, Hom, tensor and extension of scalars
https://mathoverflow.net/questions/217937

A sufficient condition is finite degree of the scalar extension. No smoothness,
admissibility, or generation assumptions are then needed on either representation.
-/
namespace OMA.S_mo_217937
open scoped TensorProduct
variable {F E G V W : Type} [Field F] [Field E] [Algebra F E] [Group G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def homSpace (ρ : Representation F G V) (σ : Representation F G W) : Submodule F (V →ₗ[F] W) where
  carrier := { f | ∀ g v, f (ρ g v) = σ g (f v) }
  zero_mem' := by simp
  add_mem' := by intro f h hf hh g v; simp [hf g v, hh g v]
  smul_mem' := by intro a f hf g v; simp [hf g v]
def evalAt (ρ : Representation F G V) (σ : Representation F G W) (v : V) : homSpace ρ σ →ₗ[F] W where
  toFun f := f.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Unique tensor preimage under the natural Hom base-change map, tested on the
scalar-extension generators `1 ⊗ v`. -/
theorem main : ∀ (F E G V W : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Group G] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : Representation F G V) (σ : Representation F G W)
    (f : E ⊗[F] V →ₗ[E] E ⊗[F] W),
    (∀ g x, f ((ρ g).baseChange E x) = (σ g).baseChange E (f x)) →
    ∃! z : E ⊗[F] homSpace ρ σ, ∀ v, (evalAt ρ σ v).lTensor E z = f (1 ⊗ₜ[F] v) := by sorry
end OMA.S_mo_217937
