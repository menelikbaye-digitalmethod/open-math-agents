import Mathlib

/-!
# Split middle objects in locally finite linear abelian categories

Erez Lapid and Alberto Mínguez, *Conjectures and results about parabolic
induction of representations of GLₙ(F)*, Section 5.7, the splitting
criterion proved for sequence (5.4).
https://arxiv.org/abs/1911.04281

In a complex-linear abelian category with finite-dimensional Hom spaces,
a short exact sequence splits if its middle object is isomorphic to
the biproduct of its end objects. The middle-object isomorphism is
given without any compatibility with the short exact sequence.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_arxiv_1911_04281

theorem main : ∀ {C : Type*} [Category C] [Abelian C] [Linear ℂ C]
    (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (S : ShortComplex C), S.ShortExact →
    Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) → Nonempty S.Splitting := by
  sorry

end OMA.S_arxiv_1911_04281
