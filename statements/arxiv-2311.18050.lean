import Mathlib

/-!
# Convex and conical hulls in a rational affine hyperplane

Andrés Ibáñez Núñez, *Refined Harder-Narasimhan filtrations in moduli theory*,
Lemma 5.2.17. https://arxiv.org/abs/2311.18050

Suppose a nonempty finite set lies in the hyperplane of vectors whose inner
product with a fixed vector is one. Translating the convex hull along the
normal by the reciprocal squared norm reaches zero exactly when the original
set generates the normal by a nonnegative linear combination.
-/

namespace OMA.S_arxiv_2311_18050

open scoped Pointwise

theorem main : ∀ {N : Type*} [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    (B : LinearMap.BilinForm ℚ N) (_hsym : B.IsSymm)
    (hpos : ∀ x ≠ 0, 0 < B x x) (S : Finset N) (hne : S.Nonempty)
    (γ : N) (hγ : ∀ x ∈ S, B γ x = 1),
    (0 : N) ∈ convexHull ℚ ((-(B γ γ)⁻¹ • γ) +ᵥ (S : Set N)) ↔
      ∃ c : N → ℚ, (∀ x ∈ S, 0 ≤ c x) ∧ ∑ x ∈ S, c x • x = γ := by
  sorry

end OMA.S_arxiv_2311_18050
