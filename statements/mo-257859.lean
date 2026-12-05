import Mathlib

/-!
# First Hochschild cohomology of a local self-injective algebra

Source: https://mathoverflow.net/questions/257859
Credit: @romechenko

An algebra is self-injective here when its left regular module is
injective. The theorem states nonvanishing, which would answer the
source's question about a possible vanishing example in the negative.
Both Ext arguments are the regular bimodule.
-/

open scoped TensorProduct

namespace OMA.S_mo_257859

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      IsLocalRing A → Module.Injective A A → ¬ IsSemisimpleRing A →
      letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
      let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
      Nontrivial (CategoryTheory.Abelian.Ext regular regular 1) := by
  sorry

end OMA.S_mo_257859
