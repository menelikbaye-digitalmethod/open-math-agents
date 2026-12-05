import OMAStatements.S_mo_325199
import Mathlib

open Set

namespace OMA.P_mo_325199

private theorem eq_of_openSegment_max {E : Type} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) {x y z : E} {c : ℝ}
    (hx : f x ≤ c) (hy : f y ≤ c) (hz : z ∈ openSegment ℝ x y)
    (hlevel : f z = c) : f x = c := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hconv := hf.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
  simp only [smul_eq_mul] at hconv
  rw [hlevel] at hconv
  apply le_antisymm hx
  by_contra! hlt
  have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith only [hconv, hsum, mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left hy hb.le]

end OMA.P_mo_325199

open OMA.P_mo_325199

theorem OMA.solution : type_of% @OMA.S_mo_325199.main := by
  intro n f hf _ _
  constructor
  · intro hflat c z hlevel
    change f z = c at hlevel
    apply mem_extremePoints_iff_left.mpr
    refine ⟨le_of_eq hlevel, ?_⟩
    intro x hx y hy hz
    change f x ≤ c at hx
    change f y ≤ c at hy
    by_contra hxz
    have hzy : z ≠ y := by
      intro h
      subst y
      exact hxz (right_mem_openSegment_iff.mp hz)
    have hfx := eq_of_openSegment_max hf hx hy hz hlevel
    apply hflat x z hxz
    intro w hw
    rw [hfx]
    by_cases hwz : w = z
    · rw [hwz, hlevel]
    have hwc := hf.le_on_segment (mem_univ x) (mem_univ z) hw
    rw [hfx, hlevel, max_self] at hwc
    have hxzy := mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ x y hz)
    have hxwz := mem_segment_iff_wbtw.mp hw
    have hzw := (hxzy.trans_left_right hxwz).mem_segment
    exact eq_of_openSegment_max hf hwc hy
      (mem_openSegment_of_ne_left_right hwz (Ne.symm hzy) hzw) hlevel
  · intro hext x y hxy hconst
    let z := midpoint ℝ x y
    have hz : z ∈ openSegment ℝ x y := midpoint_mem_openSegment x y
    have hlevel : z ∈ {w | f w = f x} :=
      hconst z (openSegment_subset_segment ℝ x y hz)
    have hy : y ∈ {w | f w ≤ f x} := by
      change f y ≤ f x
      exact (hconst y (right_mem_segment ℝ x y)).le
    have hx : x ∈ {w | f w ≤ f x} := by
      change f x ≤ f x
      exact le_rfl
    have hz' := (mem_extremePoints.mp (hext (f x) hlevel)).2 x hx y hy hz
    exact hxy (hz'.1.trans hz'.2.symm)
