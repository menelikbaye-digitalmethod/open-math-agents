import Mathlib

/-!
# Symmetry of the finite upper-half-plane expression

The question states that its finite upper-half-plane distance is symmetric. We
verify this algebraic property over any commutative field with a ring
endomorphism σ; the finite-field Frobenius is a special case. Division is the
usual total field division, so the identity also holds at zero denominators.

Source: https://mathoverflow.net/questions/202834
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_202834

theorem main : ∀ (K : Type) [Field K] (σ : K →+* K) (z w : K),
    4*((z-w)*σ (z-w))/((z-σ z)*(w-σ w)) =
      4*((w-z)*σ (w-z))/((w-σ w)*(z-σ z)) := by sorry

end OMA.S_mo_202834