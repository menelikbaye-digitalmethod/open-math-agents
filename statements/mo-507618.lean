import Mathlib

namespace OMA.S_mo_507618

def IsContraction {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) : Prop :=
  ∀ x, ‖T x‖ ≤ ‖x‖

/-- Directed inverse limits exist for pre-Hilbert spaces with linear
contractions, and preserve completeness. Binary products can fail in
both the pre-Hilbert and Hilbert categories, even for two scalar spaces. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜],
      (∀ (ι : Type) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (H : ι → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
        (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i),
        (∀ i j h, IsContraction (T i j h)) →
        (∀ i x, T i i le_rfl x = x) →
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) x, T i j hij (T j k hjk x) = T i k (hij.trans hjk) x) →
        ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace 𝕜 L)
          (π : ∀ i, L →L[𝕜] H i),
          ((∀ i, CompleteSpace (H i)) → CompleteSpace L) ∧
          (∀ i, IsContraction (π i)) ∧
          (∀ i j h x, T i j h (π j x) = π i x) ∧
          ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (f : ∀ i, X →L[𝕜] H i),
            (∀ i, IsContraction (f i)) →
            (∀ i j h x, T i j h (f j x) = f i x) →
            ∃! u : X →L[𝕜] L, IsContraction u ∧ ∀ i x, π i (u x) = f i x) ∧
      ¬ (∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace 𝕜 L)
            (p q : L →L[𝕜] 𝕜),
          IsContraction p ∧ IsContraction q ∧
          ∀ (f g : 𝕜 →L[𝕜] 𝕜), IsContraction f → IsContraction g →
            ∃ u : 𝕜 →L[𝕜] L, IsContraction u ∧ ∀ x, p (u x) = f x ∧ q (u x) = g x) := by
  sorry

end OMA.S_mo_507618
