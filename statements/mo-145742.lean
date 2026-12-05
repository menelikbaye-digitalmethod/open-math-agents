import Mathlib

/-!
# Weak relative compactness in $L^1_{loc}$.

Source: https://mathoverflow.net/questions/145742
Credit: @marcusbuffett

The uniform weighted spatial L² bound alone does not imply the claimed
weak relative compactness of the family indexed by all ε in (0,1].
Here ν is the finite, nonzero velocity measure M(v) dv, and failure
already occurs on a bounded time-space box, since restriction to that
box is a continuous linear map from the local space to its L¹ space.
Each spatial time slice is locally integrable and the family is constant
in time, so it is continuous as a map into the unweighted local L¹ space.
-/

namespace OMA.S_mo_145742

open MeasureTheory Set

abbrev Velocity := ℝ × ℝ × ℝ
abbrev Phase := ℝ × ℝ × ℝ × Velocity

noncomputable def phaseMeasure (ν : Measure Velocity) : Measure Phase :=
  volume.prod (volume.prod (volume.prod ν))

noncomputable def boxMeasure (ν : Measure Velocity) : Measure (ℝ × Phase) :=
  (volume.restrict (Ioc 1 2 : Set ℝ)).prod
    ((volume.restrict (Ioc 0 1 : Set ℝ)).prod
      ((volume.restrict (Ioc 0 1 : Set ℝ)).prod
        ((volume.restrict (Ioc 0 1 : Set ℝ)).prod ν)))

noncomputable def weakToL1 {μ : Measure (ℝ × Phase)} (f : WeakSpace ℝ (Lp ℝ 1 μ)) : Lp ℝ 1 μ :=
  (toWeakSpace ℝ (Lp ℝ 1 μ)).symm f

def transformed (φ : ℝ → ℝ → Phase → ℝ) (ε : ℝ) (p : ℝ × Phase) : ℝ :=
  2 * φ ε p.1 p.2 + ε * φ ε p.1 p.2 ^ 2

theorem main :
  ∀ (ν : Measure Velocity), IsFiniteMeasure ν → 0 < ν Set.univ →
    ∃ (φ : ℝ → ℝ → Phase → ℝ) (C : ℝ), 0 < C ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t x, φ ε t x = φ ε 0 x) ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t, MeasureTheory.LocallyIntegrable (φ ε t)) ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t > 0,
        MeasureTheory.MemLp (φ ε t) 2 (phaseMeasure ν) ∧
          (∫ x, φ ε t x ^ 2 ∂phaseMeasure ν) < C) ∧
      ∃ (F : ℝ → WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (boxMeasure ν))),
        (∀ ε ∈ Set.Ioc (0 : ℝ) 1, (weakToL1 (F ε) : ℝ × Phase → ℝ) =ᵐ[boxMeasure ν]
          transformed φ ε) ∧
        ¬ IsCompact (closure (F '' Set.Ioc (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_145742
