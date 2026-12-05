import Mathlib

/-!
# Elimination after a partial specialization

Eunice Sukarto, *Orbit and Orbit Closure Containments for Cubic Surfaces*, Lemma 4.1.
https://arxiv.org/abs/2006.11688

Eliminating the Z variables and then specializing X and Y gives an ideal contained in the
one obtained by specializing X first, eliminating Z, and finally specializing Y.
Elimination is contraction along the inclusion of the retained variables.
-/

namespace OMA.S_arxiv_2006_11688

open MvPolynomial

noncomputable def specialize {k A B : Type*} [Field k] (a : A → k) :
    MvPolynomial (A ⊕ B) k →+* MvPolynomial B k :=
  eval₂Hom C (Sum.elim (C ∘ a) X)

def keepWithoutZ {Y Z W : Type*} : Y ⊕ W → Y ⊕ (Z ⊕ W) :=
  Sum.map id Sum.inr

theorem main : ∀ {k A B D E : Type*} [Field k] [Finite A] [Finite B] [Finite D] [Finite E]
    (I : Ideal (MvPolynomial (A ⊕ (B ⊕ (D ⊕ E))) k)) (a : A → k) (b : B → k),
    let includeZ := (rename (keepWithoutZ (Y := B) (Z := D) (W := E))).toRingHom
    let includeZA := (rename (Sum.map (id : A → A)
      (keepWithoutZ (Y := B) (Z := D) (W := E)))).toRingHom
    Ideal.map (specialize b) (Ideal.map (specialize a) (Ideal.comap includeZA I)) ≤
      Ideal.map (specialize b) (Ideal.comap includeZ (Ideal.map (specialize a) I)) := by
  sorry

end OMA.S_arxiv_2006_11688
