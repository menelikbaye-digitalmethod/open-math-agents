import Mathlib

/-!
# Projective Modules/Algebras: decomposition of linear functions, and the rank formula

Source: https://mathoverflow.net/questions/152939
Credit: @faddat

The question: Let `A` be a ring, `B` a finite projective `A`-algebra, and `C` a finite projective
`B`-algebra. The first thing the asker would like to prove is:

(1) The map `hom_A(B, A) ⊗_B hom_B(C, B) → hom_A(C, A)`, `f ⊗ g ↦ f ∘ g`, is a surjection.
Note that `hom_A` stands for `A`-linear maps (instead of `A`-algebra maps).

Formalisation choices.  The tag of the question is commutative algebra, so `A`, `B`, `C` are
commutative rings, `B` is an `A`-algebra and `C` is a `B`-algebra (hence an `A`-algebra, with the
compatible tower structure `IsScalarTower A B C`).  A finite projective algebra means an algebra
that is finitely generated and projective as a module (this is confirmed by the asker in the
comments).  Every element of the tensor product `hom_A(B, A) ⊗_B hom_B(C, B)` is a finite sum of
pure tensors `f ⊗ g`, and such a sum is sent to the corresponding finite sum of the composites
`f ∘ g`.  Hence the image of the map is exactly the set of finite sums of composites `f ∘ g` with
`f : B → A` an `A`-linear map and `g : C → B` a `B`-linear map, and surjectivity of the map is the
statement that every `A`-linear map `h : C → A` is such a finite sum.  This is what is stated
below; a finite sum is written as a sum indexed by `Fin n`, and `(g i).restrictScalars A` is the
`B`-linear map `g i` regarded as an `A`-linear map so that it can be composed with `f i`.
-/

namespace OMA.S_mo_152939

/-- Every `A`-linear functional on `C` is a finite sum of composites `f ∘ g` with `f : B → A`
`A`-linear and `g : C → B` `B`-linear, i.e. `hom_A(B,A) ⊗_B hom_B(C,B) → hom_A(C,A)` is onto. -/
theorem main : ∀ (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Module.Finite A B] [Module.Projective A B]
    [Module.Finite B C] [Module.Projective B C] (h : C →ₗ[A] A),
    ∃ (n : ℕ) (f : Fin n → (B →ₗ[A] A)) (g : Fin n → (C →ₗ[B] B)),
      h = ∑ i, (f i) ∘ₗ ((g i).restrictScalars A) := by
  sorry

end OMA.S_mo_152939
