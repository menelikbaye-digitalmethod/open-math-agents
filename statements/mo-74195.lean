import Mathlib

/-! # Morphism lifting to the closure
Source: https://mathoverflow.net/questions/74195

Affine regularity criterion, in coordinate rings. Write X = Spec A,
Y = Spec C and its scheme-theoretic closure as Spec B. The restriction
map i : B → C is injective (schematic density). A morphism X × Y → Y
is given by f : C → A ⊗ C. If X is flat over the base, it extends
uniquely to X × Spec B → Spec B exactly when every restricted regular
function f(i(b)) lies in the image of A ⊗ B → A ⊗ C.
This applies in particular over a field. No ambient action is assumed.
The theorem is stated on coordinate rings; contravariance explains the
order of composition in the extension equation.
-/
namespace OMA.S_mo_74195

/-- Necessary and sufficient affine regularity condition for extension to
a schematically dense affine closure, with uniqueness under flatness. -/
theorem main : ∀ {k A B C : Type} [CommRing k] [CommRing A]
    [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    [Module.Flat k A]
    (i : B →ₐ[k] C) (hi : Function.Injective i)
    (f : C →ₐ[k] TensorProduct k A C),
    (∀ b : B, f (i b) ∈
      (Algebra.TensorProduct.map (AlgHom.id k A) i).range) ↔
    ∃! g : B →ₐ[k] TensorProduct k A B,
      (Algebra.TensorProduct.map (AlgHom.id k A) i).comp g = f.comp i := by
  sorry

end OMA.S_mo_74195
