import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

namespace OMA.S_arxiv_2610_28446

/-- The orientation relation on the free rational module of oriented
geometric simplex isomorphism classes. -/
noncomputable def orientationRelations {ι : Type} (reverse : ι → ι) :
    Submodule ℚ (ι →₀ ℚ) :=
  Submodule.span ℚ (Set.range fun i => Finsupp.single i 1 + Finsupp.single (reverse i) 1)

/-- Yu, Lemma 4.1.1, the orientation-quotient assertion. The index type
consists of oriented isomorphism classes; reversal-fixed classes are
the simplices admitting an orientation-reversing automorphism. The
chosen representatives give free coordinates in the quotient. -/
theorem main :
    ∀ (ι : Type) (reverse : ι → ι) (T : Set ι),
      Function.Involutive reverse →
      (∀ i, reverse i = i → i ∉ T) →
      (∀ i, reverse i ≠ i → (i ∈ T ↔ reverse i ∉ T)) →
      ∃ e : ((ι →₀ ℚ) ⧸ orientationRelations reverse) ≃ₗ[ℚ] (T →₀ ℚ),
        (∀ i : T, e ((orientationRelations reverse).mkQ (Finsupp.single i.val 1)) =
          Finsupp.single i 1) ∧
        (∀ i, reverse i = i →
          (orientationRelations reverse).mkQ (Finsupp.single i 1) = 0) := by sorry

end OMA.S_arxiv_2610_28446
