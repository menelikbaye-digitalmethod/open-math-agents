import Mathlib

/-! # Change of enrichment and weighted colimits
Source: https://mathoverflow.net/questions/500105

Necessary special case of the proposed restriction: take both bases to be sets
(with cartesian tensor, viewed as discrete mapping spaces), and the input to
be the self-enriched category of sets, which has all small weighted colimits.
After base change its hom from A to X is F(A → X). Even the empty colimit
would require an object A with every one of these hom sets a singleton.
-/
open CategoryTheory
namespace OMA.S_mo_500105

theorem main : ∀ (F : Type ⥤ Type) [F.LaxMonoidal],
    ∃ A : Type, ∀ X : Type, Nonempty (Unique (F.obj (A → X))) := by sorry

end OMA.S_mo_500105
