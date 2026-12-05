import Mathlib
/-! # Dimension of hom spaces between indecomposable modules
Source: https://mathoverflow.net/questions/478120

Form the commutator constraints on a basis of the algebra and subtract their
rank from the product of the dimensions. `Intertwiner` is the space of
morphisms of representations. No semisimplicity assumption is needed.
-/
namespace OMA.S_mo_478120
open Module
noncomputable section
variable {k A M N : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

def Intertwiner (r : A →ₐ[k] Module.End k M) (s : A →ₐ[k] Module.End k N) :
    Submodule k (M →ₗ[k] N) where
  carrier := {f | ∀ a x, f (r a x) = s a (f x)}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg a x; simp [hf a x, hg a x]
  smul_mem' := by intro c f hf a x; simp [hf a x]

def constraints {ι : Type*} (b : Basis ι k A)
    (r : A →ₐ[k] Module.End k M) (s : A →ₐ[k] Module.End k N) :
    (M →ₗ[k] N) →ₗ[k] (ι → (M →ₗ[k] N)) where
  toFun f i := f.comp (r (b i)) - (s (b i)).comp f
  map_add' := by intros; ext i x; simp; abel
  map_smul' := by intros; ext i x; simp; module

variable [FiniteDimensional k M] [FiniteDimensional k N]
theorem main : ∀ {ι : Type*} [Fintype ι] (b : Basis ι k A)
    (r : A →ₐ[k] Module.End k M) (s : A →ₐ[k] Module.End k N),
    finrank k (Intertwiner r s) =
      finrank k M * finrank k N - finrank k (constraints b r s).range := by sorry
end
end OMA.S_mo_478120
