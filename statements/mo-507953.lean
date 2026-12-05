import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Dimension formula for the pullback of smooth affine schemes along a retraction

Source: https://mathoverflow.net/questions/507953
Credit: @yhay81

Let `A`, `B`, `C` be smooth affine schemes over a field `k`, let `r : A → B` be a retraction
(i.e. `r ∘ s = id_B` for some `s : B → A`), and let `f : C → B` be either a section or a
retraction. Suppose the pullback `A ×_B C` exists in the category of smooth affine schemes
(in particular, whenever the affine scheme pullback `Spec (R_A ⊗[R_B] R_C)` is smooth).
The question asks whether the Krull dimension formula
`dim (A ×_B C) = dim A + dim C - dim B` always holds.

Stated here contravariantly via coordinate `k`-algebras `A`, `B`, `C` (smooth `k`-algebras
via `Algebra.Smooth k`, with `dim (Spec R) = ringKrullDim R`): `r` is the structure map
`B →ₐ[k] A` with left inverse `s : A →ₐ[k] B`, `f` is `B →ₐ[k] C` with either a right or
left inverse, and assuming `A ⊗[B] C` is smooth and nontrivial over `k`, whether
`ringKrullDim (A ⊗[B] C) + ringKrullDim B = ringKrullDim A + ringKrullDim C`.

Not stated here: non-`k`-scheme versions over an arbitrary base ring `ℤ`, or pullbacks in
smooth affine schemes that do not agree with the scheme-theoretic fiber product.
-/

namespace OMA.S_mo_507953

open scoped TensorProduct

theorem main :
    ∀ (k A B C : Type) [Field k] [CommRing A] [CommRing B] [CommRing C]
      [Algebra k A] [Algebra k B] [Algebra k C]
      [Nontrivial A] [Nontrivial B] [Nontrivial C]
      [Algebra.Smooth k A] [Algebra.Smooth k B] [Algebra.Smooth k C]
      [Algebra B A] [IsScalarTower k B A]
      [Algebra B C] [IsScalarTower k B C],
      (∃ s : A →ₐ[k] B, s.comp (IsScalarTower.toAlgHom k B A) = AlgHom.id k B) →
      ((∃ g : C →ₐ[k] B, (IsScalarTower.toAlgHom k B C).comp g = AlgHom.id k C) ∨
       (∃ g : C →ₐ[k] B, g.comp (IsScalarTower.toAlgHom k B C) = AlgHom.id k B)) →
      Algebra.Smooth k (A ⊗[B] C) →
      Nontrivial (A ⊗[B] C) →
      ringKrullDim (A ⊗[B] C) + ringKrullDim B =
        ringKrullDim A + ringKrullDim C := by
  sorry

end OMA.S_mo_507953
