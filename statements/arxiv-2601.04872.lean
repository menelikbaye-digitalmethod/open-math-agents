import Mathlib

/-!
# Value-group index for a composite valuation

Franz-Viktor Kuhlmann, *On algebraically maximal valued fields that are not
defectless*, Lemma 4.2.
https://arxiv.org/abs/2601.04872

Identify the larger value group of the composite valuation with Γ, the smaller
value group with H and the larger residual value group with J. The smaller
residual value group is H ∩ J, and equality of the coarsened value groups says
that H maps onto Γ/J. The lemma identifies the two ramification indices.
-/

namespace OMA.S_arxiv_2601_04872

theorem main : ∀ (Γ : Type) [CommGroup Γ] (H J : Subgroup Γ),
    Function.Surjective (fun h : H => (h.val : Γ ⧸ J)) →
    H.index = (H ⊓ J).relIndex J := by
  sorry

end OMA.S_arxiv_2601_04872
