import Mathlib

/-!
# Extending projective modules from a principal open subset

Source: https://mathoverflow.net/questions/300755 (Minseon Shin, 2018-05-21; CC BY-SA).
Credit: @Toolbloxindex

Let $A$ be a regular Noetherian ring, let $f$ be an element of $A$ with regular quotient
$A/(f)A$, and let $N$ be a finitely generated projective $A[f^{-1}]$-module.
Does there necessarily exist a finitely generated projective $A$-module $M$ such that $M \otimes_{A} A[f^{-1}] \simeq N$ as $A[f^{-1}]$-modules?

Conventions: Rings are commutative with identity. Mathlib's `IsRegularRing` includes
Noetherianity and regularity at every prime localization. The quotient uses the principal ideal
`Ideal.span {f}`, and `Localization.Away f` inverts the powers of `f`. Modules are bundled in
`ModuleCat`, with finite generation and projectivity expressed by `Module.Finite` and
`Module.Projective`. The given module can have a carrier in any universe. The extending
module uses the maximum of the ring and given module universes. Scalar extension places the
localization on the left to use its canonical
module action on the tensor product. Tensor symmetry identifies this with the displayed
factor order. The isomorphism is a linear equivalence over the localization.

Not stated here: Quillen's original formulation and the special cases and references discussed
in the question comments.
-/

namespace OMA.S_mo_300755

open scoped TensorProduct

universe u v

theorem main :
    ∀ (A : Type u) [CommRing A] [IsRegularRing A]
      (f : A) [IsRegularRing (A ⧸ Ideal.span ({f} : Set A))]
      (N : ModuleCat.{v} (Localization.Away f))
      [Module.Finite (Localization.Away f) N] [Module.Projective (Localization.Away f) N],
      ∃ M : ModuleCat.{max u v} A,
        Module.Finite A M ∧ Module.Projective A M ∧
          Nonempty ((Localization.Away f ⊗[A] M) ≃ₗ[Localization.Away f] N) := by
  sorry

end OMA.S_mo_300755
