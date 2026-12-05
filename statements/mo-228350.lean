import Mathlib

/-! # Integral-like concepts
Source: https://mathoverflow.net/questions/228350
-/

open Set

namespace OMA.S_mo_228350

/-- Functions are represented by extensions to `ℝ`; the first condition says
that neither the domain nor the value depends on the extension. The last
condition asks for an example which is not even additive in its integrand. -/
theorem main :
    ∃ (D : ℝ → ℝ → (ℝ → ℝ) → Prop) (J : ℝ → ℝ → (ℝ → ℝ) → ℝ),
      (∀ a b f g, a ≤ b → EqOn f g (Icc a b) →
        (D a b f ↔ D a b g) ∧ J a b f = J a b g) ∧
      (∀ a b k, a ≤ b → 0 ≤ k →
        D a b (fun _ => k) ∧ J a b (fun _ => k) = (b - a) * k) ∧
      (∀ a a' b' b f, a ≤ a' → a' ≤ b' → b' ≤ b → D a b f → D a' b' f) ∧
      (∀ a b f g, a ≤ b → D a b f → D a b g →
        (∀ x ∈ Icc a b, f x ≤ g x) → J a b f ≤ J a b g) ∧
      (∀ a b c f, a ≤ b → b ≤ c → D a c f →
        J a c f = J a b f + J b c f) ∧
      (∃ a b f g, a < b ∧ D a b f ∧ D a b g ∧ D a b (f + g) ∧
        J a b (f + g) ≠ J a b f + J a b g) := by
  sorry

end OMA.S_mo_228350
