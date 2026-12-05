import Mathlib

namespace OMA.S_mo_208745

/-- For every finite group, the transfer from its abelianization to the
abelianization of its commutator subgroup is the trivial homomorphism. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G],
    Abelianization.lift (MonoidHom.transfer
      (Abelianization.of : commutator G →* Abelianization (commutator G))) = 1 := by
  sorry

end OMA.S_mo_208745
