import Mathlib

/-! Source: https://mathoverflow.net/questions/99679 -/

open TensorProduct

namespace OMA.S_mo_99679

/-- Over a Noetherian ring, a module is finitely generated if its scalar
extension along some faithfully flat algebra is finitely generated. -/
theorem main : ∀ (R S M : Type) [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M],
    Module.FaithfullyFlat R S → Module.Finite S (S ⊗[R] M) →
    Module.Finite R M := by sorry

end OMA.S_mo_99679
