import Mathlib

/-! # Question about a paper on approximate identities
Source: https://mathoverflow.net/questions/363320

Boundedness is boundedness of the entire range of pairs. The formal product
of two elements is represented by its left action on the ternary algebra.
-/
namespace OMA.S_mo_363320

open Filter

theorem main : ∀ {𝕜 A ι : Type*} [RCLike 𝕜] [NormedAddCommGroup A]
    [NormedSpace 𝕜 A] [CompleteSpace A] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (T : A →ₗ[𝕜] A →ₗ[𝕜] A →ₗ[𝕜] A),
    (∀ a b c, ‖T a b c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖) →
    (∀ a b c d f, T (T a b c) d f = T a (T b c d) f ∧
      T a (T b c d) f = T a b (T c d f)) →
    ∃ L : A → A → (A →L[𝕜] A),
      (∀ a b x, L a b x = T a b x) ∧
      (∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖) ∧
      (∀ a b c d, (L a b).comp (L c d) = L (T a b c) d) ∧
      ∀ (e f : ι → A),
        (Bornology.IsBounded (Set.range fun i => (e i, f i)) ↔
          ∃ M : ℝ, ∀ i, ‖e i‖ ≤ M ∧ ‖f i‖ ≤ M) ∧
        ((∀ x, Tendsto (fun i => T (e i) (f i) x) atTop (nhds x)) ↔
         (∀ x, Tendsto (fun i => L (e i) (f i) x) atTop (nhds x))) := by
  sorry

end OMA.S_mo_363320
