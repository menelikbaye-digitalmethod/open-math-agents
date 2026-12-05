import Mathlib

/-!
# Killing vector field with integral orthogonal distribution
https://mathoverflow.net/questions/277371
-/
namespace OMA.S_mo_277371

/-- The Euclidean right half-plane, with its induced Riemannian distance. -/
abbrev H := {z : ℂ // 0 < z.re}

/-- Vertical translation is the flow of the constant unit field `I`. -/
def flow (t : ℝ) (z : H) : H := ⟨z.val + t * Complex.I, by simpa [Complex.add_re, Complex.mul_re] using z.property⟩

/-- The fibers of the imaginary coordinate are the orthogonal leaves.
The ambient isometry orbits instead are precisely the fibers of the real coordinate. -/
theorem main :
    (∀ t : ℝ, Isometry (flow t)) ∧
    (∀ z : H, flow 0 z = z) ∧
    (∀ (s t : ℝ) (z : H), flow (s + t) z = flow s (flow t z)) ∧
    (∀ z w : H, (∃ f : H ≃ᵢ H, f z = w) ↔ z.val.re = w.val.re) ∧
    (∀ z : H, ∃ w : H, z.val.im = w.val.im ∧ ¬ (∃ f : H ≃ᵢ H, f z = w)) := by sorry

end OMA.S_mo_277371
