import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem param101 (a b p : ℝ²) :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, ∀ i, p i = a i + t * (b i - a i) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, fun i => ?_⟩
    simp [AffineMap.lineMap_apply_module]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i
    simp [AffineMap.lineMap_apply_module]
    rw [ht i]
    ring

theorem slope_eq {a b c : ℝ²} (hab : a 0 ≠ b 0) (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    (c 1 - a 1) * (b 0 - a 0) = (b 1 - a 1) * (c 0 - a 0) := by
  have hne : a ≠ b := fun e => hab (by rw [e])
  have hc : c ∈ line[ℝ, a, b] :=
    h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  rw [param101] at hc
  obtain ⟨t, ht⟩ := hc
  rw [ht 0, ht 1]
  ring

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro S T h t ht
  exact OMA.Fable.slope_eq (h t ht).1 (h t ht).2
