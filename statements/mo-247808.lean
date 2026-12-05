import Mathlib

/-! Conjugacy-invariance of sections of the etale homotopy exact sequence.
Source: https://mathoverflow.net/questions/247808 -/

namespace OMA.S_mo_247808

open CategoryTheory

/-- In the fiber-functor description, `R` restricts paths to the base and
`iₐ`, `iₓ` identify the restrictions with the fixed base fiber functor.
Geometric paths lie over its identity; by exactness the geometric loops at
`Fₓ` are the kernel of restriction there. Changing geometric path yields
exactly the orbit of the transported section under those loops. -/
theorem main : ∀ {C D : Type*} [Category C] [Category D]
    {Fₐ Fₓ : C} (R : C ⥤ D) {B : D} (iₐ : R.obj Fₐ ≅ B) (iₓ : R.obj Fₓ ≅ B)
    (s : Aut B →* Aut Fₐ),
    (∀ g, iₐ.symm ≪≫ R.mapIso (s g) ≪≫ iₐ = g) →
    (γ : Fₐ ≅ Fₓ) → (R.mapIso γ = iₐ ≪≫ iₓ.symm) →
    ((∀ g, iₓ.symm ≪≫ R.mapIso (γ.symm ≪≫ s g ≪≫ γ) ≪≫ iₓ = g) ∧
    ∀ t : Aut B → Aut Fₓ,
      (∃ δ : Fₐ ≅ Fₓ, R.mapIso δ = iₐ ≪≫ iₓ.symm ∧
        ∀ g, t g = δ.symm ≪≫ s g ≪≫ δ) ↔
      (∃ k : Aut Fₓ, R.mapIso k = Iso.refl (R.obj Fₓ) ∧
        ∀ g, t g = k.symm ≪≫ (γ.symm ≪≫ s g ≪≫ γ) ≪≫ k)) := by sorry

end OMA.S_mo_247808
