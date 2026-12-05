import Mathlib

/-!
# A robust splitting of independent sets of a matroid union

Source: https://mathoverflow.net/questions/292217
Credit: @journeyseeker29-dotcom

Let `M` be a matroid and `M² = M ∨ M` the union of `M` with itself: a set is independent in `M²`
when it is the disjoint union `I₁ ∪ I₂` of two independent sets of `M`. Fix for every independent set
`I` of `M²` such a splitting `P(I) = (I₁, I₂)`. The question: is there a splitting `P` that is robust,
i.e. whenever `|I △ I'|` is small, say at most `2`, both `|I₁ △ I'₁|` and `|I₂ △ I'₂|` are small, say at
most some constant? We state the positive answer.

Reading choices:
* "Some constant" is a single constant `c` for all matroids (a bound depending on `M` would be trivial,
  e.g. the rank of `M`). The matroid is on a finite type, as in the source's finite setting; the
  question allows restricting to graphic matroids "if it helps", and we state the general case asked.
* A posted answer shows that the analogous statement fails for the union of two different matroids
  `M ∨ N`; the question as asked, for `M ∨ M`, is the statement here.
* Symmetric differences are measured with `Set.ncard`.
-/

namespace OMA.S_mo_292217

/-- `I` is independent in the matroid union `M ∨ M`. -/
def IsUnionIndep {α : Type} (M : Matroid α) (I : Set α) : Prop :=
  ∃ I₁ I₂ : Set α, M.Indep I₁ ∧ M.Indep I₂ ∧ Disjoint I₁ I₂ ∧ I = I₁ ∪ I₂

/-- There is a constant `c` such that every finite matroid admits a robust splitting of the
independent sets of `M ∨ M`. -/
theorem main : ∃ c : ℕ, ∀ (α : Type) [Finite α] (M : Matroid α),
    ∃ P : Set α → Set α × Set α,
      (∀ I, IsUnionIndep M I →
        M.Indep (P I).1 ∧ M.Indep (P I).2 ∧ Disjoint (P I).1 (P I).2 ∧ (P I).1 ∪ (P I).2 = I) ∧
      ∀ I I', IsUnionIndep M I → IsUnionIndep M I' → (symmDiff I I').ncard ≤ 2 →
        (symmDiff (P I).1 (P I').1).ncard ≤ c ∧ (symmDiff (P I).2 (P I').2).ncard ≤ c := by
  sorry

end OMA.S_mo_292217
