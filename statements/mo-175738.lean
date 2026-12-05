import Mathlib

/-!
# A fixed element in a rank-two abelian 2-group
The question observes that every automorphism fixes a₁^(2^(k₁-1)) when
k₁ > k₂. This proves the example k₁ = 2, k₂ = 1: every automorphism of
ℤ/4ℤ × ℤ/2ℤ fixes (2,0).

Source: https://mathoverflow.net/questions/175738
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_175738

theorem main : ∀ f : (ZMod 4 × ZMod 2) ≃+ (ZMod 4 × ZMod 2),
    f (2,0) = (2,0) := by sorry

end OMA.S_mo_175738