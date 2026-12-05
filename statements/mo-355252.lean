import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_355252

private def unitInterval : Set ℝ := Set.Icc 0 1

private noncomputable def overlap {ι : Type} (I : ι → Set ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' i, if x ∈ I i then 1 else 0

private def boundedPacking {ι : Type} (I : ι → Set ℝ) : Prop := by
  classical
  exact ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, a < b →
    (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤
      ENNReal.ofReal (K * (b - a))

/-- MathOverflow 355252. For intervals of positive length satisfying the
packing bound, does the overlap count belong to every finite L^p, p ≥ 1,
and have an exponential tail? -/
theorem main :
    ∀ (ι : Type) (I : ι → Set ℝ),
      (∀ i, (I i).OrdConnected ∧ I i ⊆ unitInterval ∧ 0 < volume (I i)) →
      boundedPacking I →
      (∀ᵐ x ∂(volume.restrict unitInterval), overlap I x < ⊤) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
        MemLp (fun x => (overlap I x).toReal) p (volume.restrict unitInterval)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
        volume {x ∈ unitInterval | (n : ℝ≥0∞) ≤ overlap I x} ≤
          ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) := by
  sorry

end OMA.S_mo_355252
