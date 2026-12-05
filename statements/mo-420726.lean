import Mathlib

/-! # The monodromy in the proof of Little Picard via Klein's J
Source: https://mathoverflow.net/questions/420726

We use the established covering property of the restriction of J, together
with holomorphy and absence of critical points above the twice-punctured plane.
-/
namespace OMA.S_mo_420726

def B := {w : ℂ // w ≠ 0 ∧ w ≠ 1}

def E (J : ℂ → ℂ) := {w : ℂ // 0 < w.im ∧ J w ≠ 0 ∧ J w ≠ 1}

instance : TopologicalSpace B := inferInstanceAs (TopologicalSpace {w : ℂ // w ≠ 0 ∧ w ≠ 1})
instance (J : ℂ → ℂ) : TopologicalSpace (E J) := inferInstanceAs (TopologicalSpace {w : ℂ // 0 < w.im ∧ J w ≠ 0 ∧ J w ≠ 1})

def p (J : ℂ → ℂ) (x : E J) : B := ⟨J x.val, x.property.2⟩

/-- Every entire map omitting the two branch values lifts holomorphically
into the upper half-plane. -/
theorem main : ∀ (J : ℂ → ℂ), DifferentiableOn ℂ J {z : ℂ | 0 < z.im} →
    (∀ x : E J, deriv J x.val ≠ 0) → IsCoveringMap (p J) → Function.Surjective (p J) →
    ∀ (g : ℂ → ℂ), Differentiable ℂ g → (∀ z, g z ≠ 0 ∧ g z ≠ 1) →
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, 0 < (h z).im ∧ J (h z) = g z := by sorry

end OMA.S_mo_420726
