import Mathlib

/-! # Descent of a bijection to GIT quotient images
Source: https://mathoverflow.net/questions/120270

The criterion is set-theoretic and applies to the restrictions of the GIT
projections to Z and W. The types A and B denote their images; consequently
p and q are surjective. No regularity of the requested descended bijection
is assumed. The condition says exactly that f preserves and reflects the
relation of lying in the same quotient fiber.
-/
namespace OMA.S_mo_120270

theorem main : ∀ (Z W A B : Type*) (p : Z → A) (q : W → B)
    (f : Z ≃ W), Function.Surjective p → Function.Surjective q →
    ((∃ g : A ≃ B, ∀ z, g (p z) = q (f z)) ↔
      ∀ z z', p z = p z' ↔ q (f z) = q (f z')) := by
  sorry

end OMA.S_mo_120270
