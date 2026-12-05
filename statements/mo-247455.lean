import Mathlib
/-! # Necessary and sufficient condition for the foliation to induce a fibration
https://mathoverflow.net/questions/247455

Cylinder test for the proposed implication. We express smoothness and regularity of a flow in the standard covering coordinates: it has a smooth lift with nowhere-zero velocity at time zero. The projection is a local diffeomorphism, so the flow-box theorem makes the orbits leaves of a regular smooth foliation. Functions on its leaf space are represented by their orbit-invariant pullbacks (quotient topology). -/
namespace OMA.S_mo_247455
abbrev C := AddCircle (1 : ℝ)
abbrev M := C × ℝ
def proj (p : ℝ × ℝ) : M := ((p.1 : C),p.2)
theorem main : ∀ (F : ℝ → M → M) (L : ℝ → ℝ × ℝ → ℝ × ℝ), ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry L) → (∀ t p, proj (L t p) = F t (proj p)) → (∀ p, deriv (fun t => L t p) 0 ≠ 0) → (∀ p, F 0 p = p) → (∀ s t p, F (s+t) p = F s (F t p)) → (∀ p, ¬ Dense (Set.range (fun t => F t p))) → ∃ f : M → ℝ, Continuous f ∧ (∀ t p, f (F t p) = f p) ∧ ∃ p q, f p ≠ f q := by sorry
end OMA.S_mo_247455
