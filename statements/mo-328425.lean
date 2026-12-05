import Mathlib

namespace OMA.S_mo_328425

/-- Group-theoretic reduction for the question: if the subgroup upstairs is
    the inverse image of the subgroup downstairs, the induced map on quotients
    is injective; if the original map reaches every downstairs coset, it is
    also surjective. The Neron-model specialization and inverse-image identity
    themselves are not established here.
    Source: https://mathoverflow.net/questions/328425
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (G H : Type) [Group G] [Group H]
    (K : Subgroup G) [K.Normal] (L : Subgroup H) [L.Normal]
    (f : G →* H) (h : K = L.comap f),
    Function.Surjective ((QuotientGroup.mk' L).comp f) →
    Function.Bijective (QuotientGroup.map K L f h.le) := by
  sorry

end OMA.S_mo_328425