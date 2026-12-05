import Mathlib

/-! # Computing several Fourier terms to machine precision
Source: https://mathoverflow.net/questions/326532 -/

namespace OMA.S_mo_326532

/-- Can the first 32 cosine integrals be guaranteed to absolute error at most 1
    (already much weaker than machine precision) from finitely many exact point
    evaluations alone? The finite set may depend on the input, allowing adaptive
    sampling: agreement on the points queried on an input forces the same output. -/
theorem main :
    ∃ A : (ℝ → ℝ) → Fin 32 → ℝ,
      (∀ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) →
        IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi →
        ∃ s : Finset ℝ, ∀ g : ℝ → ℝ,
          Function.Periodic g (2 * Real.pi) →
          IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi →
          (∀ x ∈ s, g x = f x) → A g = A f) ∧
      (∀ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) →
        IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi →
        ∀ m : Fin 32, |A f m -
          (∫ t in (-Real.pi)..Real.pi, f t * Real.cos ((m.val : ℝ) * t))| ≤ 1) := by
  sorry

end OMA.S_mo_326532
