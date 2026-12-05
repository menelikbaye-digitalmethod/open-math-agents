import Mathlib

/-!
# Projection onto a complex coordinate line

For X={(z,0)} in ℂ², the unique closest point to (q₁,q₂) is (q₁,0). In
particular it avoids the proper subvariety {(0,0)} when q₁≠0. This proves a
coordinate-line example only, not the general algebraic-geometric claim.

Source: https://mathoverflow.net/questions/204784
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_204784

theorem main : ∀ q₁ q₂ z : ℂ,
  Complex.normSq q₂ ≤ Complex.normSq (q₁-z) + Complex.normSq q₂ ∧
  (Complex.normSq (q₁-z) + Complex.normSq q₂ = Complex.normSq q₂ ↔ z=q₁) := by sorry

end OMA.S_mo_204784