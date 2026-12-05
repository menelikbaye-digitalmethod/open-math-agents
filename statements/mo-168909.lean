import Mathlib

open scoped Manifold ContDiff TensorProduct

namespace OMA.S_mo_168909

/-- Source: MathOverflow 168909. For a (smooth, finite-dimensional, boundaryless) manifold `M` and
a `*`-algebra `A`, is `C^∞(M, A) ≅ C^∞(M) ⊗ A`?  Smoothness of a map into `A` needs a topology, so
`A` is taken to be a C*-algebra (a complete normed `*`-algebra with the C*-identity).
Real-valued smooth functions `C^∞(M, ℝ)` are tensored over `ℝ` with the underlying real vector
space of `A`; since `A` is complex this is the usual complexification.
`pairing f a` is the smooth function `x ↦ f x • a`, and `canonical` is the linear map
`C^∞(M) ⊗ A → C^∞(M, A)` induced by `f ⊗ a ↦ (x ↦ f x • a)`.  "Is isomorphic" is read as:
this canonical map is bijective, for every `M` and every `A`. -/
noncomputable def canonical {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :
    C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] A →ₗ[ℝ] C^∞⟮I, M; 𝓘(ℝ, A), A⟯ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ
      (fun f a => (⟨fun x => f x • a, f.contMDiff.smul contMDiff_const⟩ :
        C^∞⟮I, M; 𝓘(ℝ, A), A⟯))
      (fun f₁ f₂ a => by ext x; exact add_smul _ _ _)
      (fun c f a => by ext x; exact mul_smul _ _ _)
      (fun f a₁ a₂ => by ext x; exact smul_add _ _ _)
      (fun c f a => by ext x; exact smul_comm _ _ _))

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace H M] [IsManifold I ∞ M]
      (A : Type) [CStarAlgebra A],
      Function.Bijective (canonical I M A) := by
  sorry

end OMA.S_mo_168909
