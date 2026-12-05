import Mathlib
/-! # Deformations of invertible sheaves admitting global sections
https://mathoverflow.net/questions/454176

Flat Cech presentation of the edited question: M is the module of local section families,
N the module on overlaps, d the difference of restrictions. Global sections are its kernel.
Tensoring the presentation with the residue field computes the equalizer on the special
fiber (use trivializing affine opens with affine intersections). The assertion applies
more generally to any such flat presentation, without a characteristic restriction.
-/
namespace OMA.S_mo_454176
open scoped TensorProduct

theorem main : ∀ (A : Type*) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    [Module.Flat A M] (d : M →ₗ[A] N),
    (∃ s : (IsLocalRing.ResidueField A) ⊗[A] M, s ≠ 0 ∧ d.lTensor _ s = 0) →
    ∃ s : M, s ≠ 0 ∧ d s = 0 := by sorry
end OMA.S_mo_454176
