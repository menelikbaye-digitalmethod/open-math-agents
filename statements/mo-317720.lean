import Mathlib

/-!
# Additive subgroups of `ℝ²` containing a smoothly deformed circle

Source: https://mathoverflow.net/questions/317720
Credit: @artnoage

Let `S = ℝ² \ {0}` and suppose `γ` is a smooth `2π`-periodic loop in `ℝ²` that is smoothly
homotopic in `S` to the standard unit circle `t ↦ (cos t, sin t)`. If an additive subgroup `G`
of `ℝ²` contains the image of `γ`, must `G` be all of `ℝ²`?
-/

namespace OMA.S_mo_317720

theorem main :
    ∀ (G : AddSubgroup (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ),
      ContDiff ℝ (⊤ : WithTop ℕ∞) γ →
      (∀ t : ℝ, γ (t + 2 * Real.pi) = γ t) →
      (∃ H : ℝ × ℝ → ℝ × ℝ,
        ContDiffOn ℝ (⊤ : WithTop ℕ∞) H (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t + 2 * Real.pi) = H (s, t)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t) ≠ 0) ∧
        (∀ t : ℝ, H (0, t) = (Real.cos t, Real.sin t)) ∧
        (∀ t : ℝ, H (1, t) = γ t)) →
      (∀ t : ℝ, γ t ∈ G) →
      G = ⊤ := by
  sorry

end OMA.S_mo_317720
