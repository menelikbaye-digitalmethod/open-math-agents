import Mathlib

/-!
# A nonrepresentable direct sum of representable q-matroids

Source: https://arxiv.org/abs/2211.11626

Gluesing-Luerssen and Jany show that representability of two q-matroids
does not imply representability of their direct sum. Proposition 3.7
gives an example using two copies of a q-matroid over the two-element
field represented over the four-element field.

Formalization notes

* The ground space of each copy is the four-element field squared,
  viewed over the two-element field. The columns of the matrix in
  Proposition 3.7 are a basis over the two-element field, so its
  representation in these coordinates is the identity.
* A representation assigns to each base-field subspace the dimension
  of the extension-field span of its image, as in Theorem 2.3.
* Theorem 2.7 characterizes independence in the direct sum by the
  projection rank inequality for every subspace of the proposed
  independent space. Independent spaces determine the rank function.
* The direct sum has rank four by Theorem 2.8, so its representations
  can be taken to have a four-dimensional target. The finite fields
  with an algebra structure over the two-element field are its finite
  extensions.
-/

namespace OMA.S_arxiv_2211_11626

abbrev F := ZMod 2
abbrev E := GaloisField 2 2
abbrev V := E × E

noncomputable def summandRank (U : Submodule F V) : ℕ :=
  Module.finrank E (Submodule.span E (U : Set V))

def sumIndependent (U : Submodule F (V × V)) : Prop :=
  ∀ W ≤ U, Module.finrank F W ≤
    summandRank (W.map (LinearMap.fst F V V)) +
      summandRank (W.map (LinearMap.snd F V V))

noncomputable def imageRank (K : Type) [Field K] [Algebra F K]
    (g : (V × V) →ₗ[F] (Fin 4 → K)) (U : Submodule F (V × V)) : ℕ :=
  Module.finrank K (Submodule.span K (g '' (U : Set (V × V))))

theorem main :
    ∀ (K : Type) [Field K] [Finite K] [Algebra F K],
      ¬ ∃ g : (V × V) →ₗ[F] (Fin 4 → K),
        ∀ U, sumIndependent U ↔ imageRank K g U = Module.finrank F U := by
  sorry

end OMA.S_arxiv_2211_11626
