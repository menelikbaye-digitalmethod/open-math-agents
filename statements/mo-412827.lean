import Mathlib

/-!
# Jet Nestruev's proof that the exterior derivative d on a real line is not a Kähler differential

Source: https://mathoverflow.net/questions/412827
Credit: @bry789123-star

Step 1 of the proof quoted in the post: in the ℝ-algebra `A = C^∞(ℝ)` of smooth functions on
the real line, the elements `x` (the identity function) and `e^x` are algebraically independent
over ℝ. Here `A` is Mathlib's bundled algebra of smooth maps `C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯`.
The post's wider aim (that `d e^x ≠ e^x d x` in the Kähler differentials of `A`, and its
questions about steps 5 and 6) is not what is stated here.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_412827

theorem main : ∀ x e : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯, (∀ t, x t = t) → (∀ t, e t = Real.exp t) →
    AlgebraicIndependent ℝ ![x, e] := by
  sorry

end OMA.S_mo_412827
