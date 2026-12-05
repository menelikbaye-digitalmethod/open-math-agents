import Mathlib

/-!
# Why the fixed-sector expansion does not cover the Fourier integral

Source: https://mathoverflow.net/questions/350368/divisor-problem-find-the-fallacy

The expansion in the question is uniform on a fixed closed sector of the
right half-plane as its argument tends to zero. The substitution used in
the Fourier integral bounds the frequencies covered by each such sector
independently of the scale. With the proposed smoothing width 1/x, the
frequency t = x lies in the retained band but eventually outside every
fixed sector, and the complex argument of the expansion stays away from zero.
-/

open Filter

namespace OMA.S_mo_350368

noncomputable def parameter (x t : ℝ) : ℂ :=
  ⟨1 / x, -(2 * Real.pi * t) / x⟩

theorem main :
    (∀ α : ℝ, 0 ≤ α → α < Real.pi / 2 → ∀ x t : ℝ, 0 < x →
      |(parameter x t).arg| ≤ α → |t| ≤ 1 / (2 * Real.pi * Real.cos α)) ∧
    ∀ α : ℝ, 0 ≤ α → α < Real.pi / 2 → ∀ᶠ x : ℝ in atTop,
      |x| ≤ 10 * x ∧ α < |(parameter x x).arg| ∧ 2 * Real.pi ≤ ‖parameter x x‖ := by
  sorry

end OMA.S_mo_350368
