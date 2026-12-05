import Mathlib

/-!
# Addition of locally signed Radon measures in Morrey spaces

Source: https://mathoverflow.net/questions/140594

Use the local meaning of signed Radon measure from the answer. A representative
is a difference of two positive Radon measures, evaluated after restricting
both to a bounded set. Such restrictions are finite and give compatible signed
measures. Adding representatives preserves the Morrey growth bound and adds the
signed measures on every bounded region.
-/

namespace OMA.S_mo_140594

open MeasureTheory Set Metric Bornology
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Positive Borel measures finite on compact sets are Radon on this space. -/
structure RadonDifference (n : ℕ) where
  pos : Measure (Space n)
  neg : Measure (Space n)
  pos_finite : IsFiniteMeasureOnCompacts pos
  neg_finite : IsFiniteMeasureOnCompacts neg

abbrev finiteRestriction {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasureOnCompacts μ]
    {A : Set (Space n)} (hA : IsBounded A) : IsFiniteMeasure (μ.restrict A) :=
  isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne

noncomputable def RadonDifference.localize {n : ℕ} (d : RadonDifference n)
    {A : Set (Space n)} (hA : IsBounded A) : SignedMeasure (Space n) :=
  letI := d.pos_finite
  letI := d.neg_finite
  letI := finiteRestriction d.pos hA
  letI := finiteRestriction d.neg hA
  (d.pos.restrict A).toSignedMeasure - (d.neg.restrict A).toSignedMeasure

noncomputable def morreyWeight (n : ℕ) (p : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (-(n : ℝ) * (1 - p.toReal⁻¹)))

noncomputable def morreyNorm {n : ℕ} (p : ℝ≥0∞) (d : RadonDifference n) : ℝ≥0∞ :=
  ⨆ (x : Space n) (r : {r : ℝ // 0 < r}),
    morreyWeight n p r * (d.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)

theorem main :
    ∀ (n : ℕ) (p : ℝ≥0∞), 1 ≤ p →
      ∀ μ ν : RadonDifference n, morreyNorm p μ < ∞ → morreyNorm p ν < ∞ →
        ∃ σ : RadonDifference n,
          (∀ (B : Set (Space n)) (hB : IsBounded B),
            σ.localize hB = μ.localize hB + ν.localize hB) ∧
          (∀ (A B : Set (Space n)) (hA : IsBounded A) (hB : IsBounded B),
            MeasurableSet A → A ⊆ B → (σ.localize hB).restrict A = σ.localize hA) ∧
          morreyNorm p σ ≤ morreyNorm p μ + morreyNorm p ν ∧ morreyNorm p σ < ∞ := by
  sorry

end OMA.S_mo_140594
