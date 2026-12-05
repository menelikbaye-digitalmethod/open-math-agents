import Mathlib
/-! # Orthogonal FS become weak FS if you switch classes
Source: https://mathoverflow.net/questions/183054

An example in the explicitly permitted prefactorization form: rational vector spaces.
-/
namespace OMA.S_mo_183054

def Lifting (unique : Bool) {A B C D : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D] (i : A →ₗ[ℚ] B) (p : C →ₗ[ℚ] D) : Prop :=
  ∀ (u : A →ₗ[ℚ] C) (v : B →ₗ[ℚ] D), p.comp u = v.comp i →
    ∃ d : B →ₗ[ℚ] C, d.comp i = u ∧ p.comp d = v ∧
      (unique = true → ∀ e : B →ₗ[ℚ] C, e.comp i = u → p.comp e = v → e = d)

theorem main :
    (∀ (A B C D : Type) [AddCommGroup A] [Module ℚ A]
      [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
      [AddCommGroup D] [Module ℚ D] (i : A →ₗ[ℚ] B) (p : C →ₗ[ℚ] D),
      (Function.Surjective i → Function.Injective p → Lifting true i p) ∧
      (Function.Injective i → Function.Surjective p → Lifting false i p)) ∧
    ¬ Lifting true ((⊥ : Submodule ℚ ℚ).subtype)
      (0 : ℚ →ₗ[ℚ] (⊥ : Submodule ℚ ℚ)) := by sorry
end OMA.S_mo_183054
