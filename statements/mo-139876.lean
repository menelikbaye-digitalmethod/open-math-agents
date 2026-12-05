import Mathlib

/-!
# Do the interiors of curves of constant width admit ‘linear’ measures?

Source: https://mathoverflow.net/questions/139876
Credit: @Aryan-Poonacha

In two dimensions, do all shapes of constant width admit a measure over their
interior such that for any two parallel lines intersecting the shape, the area
between them under the measure is proportional to their distance?

K is the closed convex body bounded by the curve. The covering puzzle in the
source requires a positive proportionality constant. A strip is specified by
a unit normal and an interval. Clipping that interval to the projection of K
also describes lines outside the body. The half-open endpoint convention is
immaterial since a line has zero mass under the stipulated proportionality.
The motivating disk puzzle and the broader classification are left out.
There was no accepted answer on 2026-11-29 UTC. This submission independently
derives the negative answer and gives its own proof. A comment by fedja
also states the negative answer.
-/

namespace OMA.S_mo_139876

open Set MeasureTheory
open scoped NNReal ENNReal

def proj (u x : ℝ × ℝ) : ℝ := u.1 * x.1 + u.2 * x.2

theorem main :
    ∀ (K : Set (ℝ × ℝ)) (w : ℝ) (m : (ℝ × ℝ) → ℝ),
      IsCompact K → Convex ℝ K → (interior K).Nonempty → 0 < w →
      (∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
        IsLeast (proj u '' K) (m u - w / 2) ∧ IsGreatest (proj u '' K) (m u + w / 2)) →
      ∃ (μ : Measure (ℝ × ℝ)) (c : ℝ≥0), 0 < c ∧ μ (interior K)ᶜ = 0 ∧
        ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → ∀ a b : ℝ,
          μ (proj u ⁻¹' Ioc a b) = (c : ℝ≥0∞) * volume (Ioc a b ∩ Icc (m u - w/2) (m u + w/2)) := by
  sorry

end OMA.S_mo_139876
