import Mathlib

/-!
When a quartic double cover has a rational branch point r, the substitution
x = r + 1/u, y = v/u² sends that branch point to infinity and turns the
quartic into a cubic. The equivalence below proves this change of equations
for a quartic written in powers of x-r, over any field.

Source: https://mathoverflow.net/questions/236590
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236590

theorem main : ∀ (K : Type) [Field K] (c₀ c₁ c₂ c₃ u v : K), u ≠ 0 →
    ((v / u ^ 2) ^ 2 = (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3) ↔
      v ^ 2 = c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃) := by sorry

end OMA.S_mo_236590