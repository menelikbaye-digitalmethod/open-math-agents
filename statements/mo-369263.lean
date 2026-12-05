import Mathlib

/-! # Localization of Chow groups and flat base change
https://mathoverflow.net/questions/369263

Test field-extension surjectivity on X = Spec K for K/k finite separable,
after extending scalars to an algebraically closed field L over k. The
standard splitting K ⊗[k] L ≃ ∏_{σ : K →ₐ[k] L} L identifies the points
of the new scheme with the embeddings. In dimension zero there are no
rational equivalences, so CH^0 is ℤ before extension and integer tuples
afterwards. Each field factor has length one in the fiber.
-/
namespace OMA.S_mo_369263

def baseChange (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] (m : ℤ) : (K →ₐ[k] L) → ℤ := fun _ => m

theorem main : ∀ (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [FiniteDimensional k K] [Algebra.IsSeparable k K] [IsAlgClosed L],
    Function.Surjective (baseChange k K L) := by sorry

end OMA.S_mo_369263
