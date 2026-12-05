import Mathlib

/-! Source: https://mathoverflow.net/questions/461291 -/

open MeasureTheory Set
open scoped ContDiff

namespace OMA.S_mo_461291

def I : Set ℝ := Icc 0 1

/-- Can a finite convex combination solve the integral equation under the
listed assumptions on the kernel? The finite set allows the exceptional
points for smoothness of the second variable to depend on the first. -/
theorem main : ∀ (L : ℝ → ℝ → ℝ) (l : ℝ),
    l ∈ I →
    (∀ x ∈ I, ∀ y ∈ I, L x y ∈ I) →
    ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (I ×ˢ I) →
    (∀ y ∈ I, ContDiffOn ℝ ∞ (fun x => L x y) I) →
    (∀ x ∈ I, ∃ E : Finset ℝ, ContDiffOn ℝ ∞ (L x) (I \ (E : Set ℝ))) →
    (∀ x ∈ I, ∃ y ∈ I, L x y = l) →
    (∀ y ∈ I, L 0 y = l) →
    ∃ (n : ℕ) (g : Fin n → ℝ → ℝ) (γ : Fin n → ℝ),
      (∀ i, IntegrableOn (g i) I) ∧
      (∀ i t, t ∈ I → g i t ∈ I) ∧
      (∀ i, 0 ≤ γ i) ∧ (∑ i, γ i) = 1 ∧
      ∀ x ∈ I, l = ∑ i, γ i * ((∫ t in 0..x, g i t) +
        (1 - x) * L x ((∫ t in 0..x, g i t) / x)) := by sorry

end OMA.S_mo_461291
