import Mathlib

namespace OMA.S_mo_482889

open scoped TensorProduct
open UniformSpace

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The Hilbert tensor product is the completion in the tensor product inner product. -/
abbrev HilbertTensor (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :=
  Completion (E ⊗[𝕜] F)

/-- An elementary tensor in the Hilbert tensor product. -/
noncomputable def pureTensor (x : E) (y : F) : HilbertTensor 𝕜 E F :=
  ↑(x ⊗ₜ[𝕜] y)

/-- The graph of the closure of the operator acting on the first factor. -/
noncomputable def leftGraph (A : E →ₗ.[𝕜] E) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :
    Submodule 𝕜 (HilbertTensor 𝕜 E F × HilbertTensor 𝕜 E F) :=
  (Submodule.span 𝕜 {p | ∃ (x : A.domain) (y : F),
    p = (pureTensor (x : E) y, pureTensor (A x) y)}).topologicalClosure

/-- The graph of the closure of the operator acting on the second factor. -/
noncomputable def rightGraph (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (B : F →ₗ.[𝕜] F) :
    Submodule 𝕜 (HilbertTensor 𝕜 E F × HilbertTensor 𝕜 E F) :=
  (Submodule.span 𝕜 {p | ∃ (x : E) (y : B.domain),
    p = (pureTensor x (y : F), pureTensor x (B y))}).topologicalClosure

/-- MathOverflow 482889 asks whether the commutator vanishes on its natural domain.
The four graph memberships express that both compositions are defined at the same input. -/
theorem main :
    ∀ (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
      (A : E →ₗ.[𝕜] E) (B : F →ₗ.[𝕜] F), A.IsClosed → B.IsClosed →
      ∀ x a b ab ba : HilbertTensor 𝕜 E F,
        (x, b) ∈ rightGraph E B → (b, ab) ∈ leftGraph A F →
        (x, a) ∈ leftGraph A F → (a, ba) ∈ rightGraph E B → ab = ba := by
  sorry

end OMA.S_mo_482889
