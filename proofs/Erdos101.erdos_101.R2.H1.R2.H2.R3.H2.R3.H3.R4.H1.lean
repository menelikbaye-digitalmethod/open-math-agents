import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4

/-! Finite separating shear as in #81113. Reduction #87455 by @BulletproofXXII. -/
open EuclideanGeometry Finset
open scoped Classical
namespace FiniteShear
private lemma separating_projection (V : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) (V : Set ℝ²) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((V ×ˢ V).image
    (fun z : ℝ² × ℝ² => (z.2 0 - z.1 0) / (z.1 1 - z.2 1)))
  refine ⟨t, fun p hp q hq he => ?_⟩
  change p 0 + t * p 1 = q 0 + t * q 1 at he
  by_cases hy : p 1 = q 1
  · rw [hy] at he
    ext i
    fin_cases i
    · exact add_right_cancel he
    · exact hy
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by linarith)


theorem result : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4.H1 := by
  intro T

  obtain ⟨t,ht⟩ := separating_projection T
  let f : ℝ² →ₗ[ℝ] ℝ := {
    toFun := fun p => p 0 + t*p 1
    map_add' := by intro x y; simp; ring
    map_smul' := by intro r x; simp; ring }
  exact ⟨f,ht⟩
end FiniteShear
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R4.H1 := FiniteShear.result
