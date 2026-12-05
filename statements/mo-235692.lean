import Mathlib

namespace OMA.S_mo_235692

theorem main :
    ∀ (f g : ℝ → ℝ),
      ContDiffOn ℝ 1 f (Set.Icc (-Real.pi) Real.pi) →
      ContDiffOn ℝ 1 g (Set.Icc (-Real.pi) Real.pi) →
      (∀ k : ℝ,
        ∫ y in (-Real.pi)..Real.pi,
          ∫ z in (-Real.pi)..Real.pi,
            Real.cos (k * y) * Real.sin (k * |y - z|) * f y * g z = 0) →
      (∀ k : ℝ,
        ∫ y in (-Real.pi)..Real.pi,
          ∫ z in (-Real.pi)..Real.pi,
            Real.sin (k * y) * Real.sin (k * |y - z|) * f y * g z = 0) →
      (∀ y ∈ Set.Icc (-Real.pi) Real.pi, f y = 0) ∨
        (∀ z ∈ Set.Icc (-Real.pi) Real.pi, g z = 0) := by
  sorry

end OMA.S_mo_235692
