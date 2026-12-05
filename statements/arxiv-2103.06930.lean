import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Data.Rat.Cast.CharZero

open scoped TensorProduct

namespace OMA.S_arxiv_2103_06930

abbrev H₁ (G : Type*) [Group G] := ℚ ⊗[ℤ] Additive (Abelianization G)

noncomputable def classOf {G : Type*} [Group G] (g : G) : H₁ G :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of g)

/-- Kropholler, Vidussi and Walsh, Lemma 2.2, in the image description of
excessive homology. By the exact sequence in degree one, the excessive homology
of the extension by K is the span of the classes of elements of K in H₁ G.
For the extension induced on U the kernel is K ∩ U, so its image in H₁ G is
the span of the classes of elements of K ∩ U. -/
theorem main : ∀ {G : Type*} [Group G] (K U : Subgroup G) [K.Normal] [U.FiniteIndex],
    Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) =
      Submodule.span ℚ (classOf '' (↑K : Set G)) := by
  sorry

end OMA.S_arxiv_2103_06930
