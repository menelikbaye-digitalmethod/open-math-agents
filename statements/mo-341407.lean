import Mathlib

/-!
# Azumaya algebra and central separable algebra over local rings

Source: https://mathoverflow.net/questions/341407

Let `R` be a commutative local ring and `A` be a central separable `R`-algebra in the sense of
Auslander and Goldman: `A` is a faithful `R`-module whose center equals `R` and which is
projective as an `A ⊗[R] Aᵐᵒᵖ`-module. Then `A` is an Azumaya algebra in the sense of Milne:
`A` is a free `R`-module of finite rank, its center is `R`, and the canonical `R`-algebra
homomorphism `A ⊗[R] Aᵐᵒᵖ →ₐ[R] Module.End R A` is bijective (`IsAzumaya R A` and
`Module.Free R A`).
-/

namespace OMA.S_mo_341407

open scoped TensorProduct

theorem main :
    ∀ {R A : Type*} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A]
      [FaithfulSMul R A] [Algebra.IsCentral R A],
      (letI := instModuleTensorProductMop R A; Module.Projective (A ⊗[R] Aᵐᵒᵖ) A) →
      IsAzumaya R A ∧ Module.Free R A := by
  sorry

end OMA.S_mo_341407
