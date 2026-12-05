import Mathlib

/-!
# Normalized Abel constants for two conjugate pairs of recurrences

Source: https://arxiv.org/html/2503.00579v3 (Section 1 and the corrigendum)
-/

open Filter
open scoped Topology

namespace OMA.S_arxiv_2503_00579

noncomputable def mapA (x : ℝ) : ℝ := x * (1 - x)
noncomputable def mapB (x : ℝ) : ℝ := x / (1 + x + x ^ 2)
noncomputable def mapI (x : ℝ) : ℝ := x / (1 + x - x ^ 2)
noncomputable def mapJ (x : ℝ) : ℝ := x * (1 + x) / (1 + 2 * x)
noncomputable def changeCoordinate (x : ℝ) : ℝ := x / (1 + x)

noncomputable def normalizedOrbit (f : ℝ → ℝ) (c x : ℝ) (n : ℕ) : ℝ :=
  (f^[n] x)⁻¹ - (n : ℝ) - c * Real.log (n : ℝ)

/-- The four constants are normalized by the logarithmic term of their
iterational asymptotics. Both interrelations hold for every positive input. -/
theorem main :
    ∀ x : ℝ, 0 < x → ∃ B J : ℝ,
      Tendsto (normalizedOrbit mapB 1 x) atTop (𝓝 B) ∧
      Tendsto (normalizedOrbit mapA 1 (changeCoordinate x)) atTop (𝓝 (B + 1)) ∧
      Tendsto (normalizedOrbit mapJ (-1) x) atTop (𝓝 J) ∧
      Tendsto (normalizedOrbit mapI (-1) (changeCoordinate x)) atTop (𝓝 (J + 1)) := by
  sorry

end OMA.S_arxiv_2503_00579
