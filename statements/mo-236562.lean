import Mathlib

/-!
For the finite-time attractor defined in the question, a complete flow cannot
reach a critical point from a different point: every flow map is invertible
and fixes critical points. Thus the union of these attractors is exactly the
chosen set of critical points. This is a statement about finite-time hitting,
not convergence as time tends to infinity.

Source: https://mathoverflow.net/questions/236562
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236562

theorem main : ∀ (X : Type) (F : ℝ → X → X) (C : Set X),
    (∀ p, F 0 p = p) →
    (∀ s t p, F (s+t) p = F s (F t p)) →
    (∀ c ∈ C, ∀ t, F t c = c) →
    ∀ p, (∃ c ∈ C, ∃ t, F t p = c) ↔ p ∈ C := by sorry

end OMA.S_mo_236562