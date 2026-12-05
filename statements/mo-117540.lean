import Mathlib

/-!
# Immersions of Topoi
Source: https://mathoverflow.net/questions/117540

Necessary real-line restriction of the proposed characterization: pulling back
any intrinsic predicate on geometric morphisms along the sheaf-topos construction
gives a predicate on continuous maps invariant under postcomposition with a
homeomorphism (which induces an equivalence of topoi). For smooth real functions,
full rank means nonvanishing of the scalar derivative at every point.
-/
namespace OMA.S_mo_117540

theorem main : ∃ P : C(ℝ, ℝ) → Prop,
    (∀ (f : C(ℝ, ℝ)) (h : ℝ ≃ₜ ℝ), P ((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp f) ↔ P f) ∧
    (∀ f : C(ℝ, ℝ), ContDiff ℝ ⊤ f → (P f ↔ ∀ x : ℝ, deriv f x ≠ 0)) := by sorry

end OMA.S_mo_117540
