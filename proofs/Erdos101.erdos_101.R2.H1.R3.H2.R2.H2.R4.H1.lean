import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1
  intro S
  have hex : ∀ s : Finset ℝ, ∃ x : ℝ, x ∉ s := by
    intro s
    first
    | exact Infinite.exists_notMem_finset s
    | exact Infinite.exists_not_mem_finset s
  obtain ⟨t, ht⟩ := hex (({1, -1} : Finset ℝ)
    ∪ (S ×ˢ S).image (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
    ∪ (S ×ˢ S).image (fun pq : ℝ² × ℝ² => -(pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0)))
  have ht1 : t ≠ 1 := fun h => ht (by simp [h])
  have ht2 : t ≠ -1 := fun h => ht (by simp [h])
  have key0 : ∀ p ∈ S, ∀ q ∈ S, p 1 ≠ q 1 → p 0 - q 0 + t * (p 1 - q 1) ≠ 0 := by
    intro p hp q hq hne hsum
    apply ht
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    show -(p 0 - q 0) / (p 1 - q 1) = t
    have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hne
    rw [div_eq_iff hd]; linarith
  have key1 : ∀ p ∈ S, ∀ q ∈ S, p 0 ≠ q 0 → p 1 - q 1 + t * (p 0 - q 0) ≠ 0 := by
    intro p hp q hq hne hsum
    apply ht
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    show -(p 1 - q 1) / (p 0 - q 0) = t
    have hd : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hne
    rw [div_eq_iff hd]; linarith
  have htt : 1 - t ^ 2 ≠ 0 := by
    intro h
    have h' : (1 - t) * (1 + t) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact ht1 (by linarith)
    · exact ht2 (by linarith)
  let m : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![v 0 + t * v 1, v 1 + t * v 0]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp <;> ring }
  have hm0 : ∀ v, m v 0 = v 0 + t * v 1 := fun v => rfl
  have hm1 : ∀ v, m v 1 = v 1 + t * v 0 := fun v => rfl
  have hinj : Function.Injective m := by
    intro v w h
    have h0 : v 0 + t * v 1 = w 0 + t * w 1 := by rw [← hm0, ← hm0, h]
    have h1 : v 1 + t * v 0 = w 1 + t * w 0 := by rw [← hm1, ← hm1, h]
    have ha : (v 0 - w 0) * (1 - t ^ 2) = 0 := by linear_combination h0 - t * h1
    have ha' : v 0 - w 0 = 0 := (mul_eq_zero.mp ha).resolve_right htt
    have hb : v 1 - w 1 = 0 := by linear_combination h1 - t * ha'
    ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  let M := LinearEquiv.ofInjectiveEndo m hinj
  let E := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  refine ⟨E.trans (M.trans E.symm), ?_⟩
  have he0 : ∀ v : ℝ², ((E.trans (M.trans E.symm)) v) 0 = v 0 + t * v 1 := fun v => rfl
  have he1 : ∀ v : ℝ², ((E.trans (M.trans E.symm)) v) 1 = v 1 + t * v 0 := fun v => rfl
  intro p hp q hq hpq
  rw [he0, he0, he1, he1]
  constructor
  · intro h
    by_cases h1 : p 1 = q 1
    · apply hpq
      have h0 : p 0 = q 0 := by rw [h1] at h; linarith
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
    · exact key0 p hp q hq h1 (by linarith)
  · intro h
    by_cases h0 : p 0 = q 0
    · apply hpq
      have h1 : p 1 = q 1 := by rw [h0] at h; linarith
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
    · exact key1 p hp q hq h0 (by linarith)

end ODStep_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := ODStep_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H1.leaf
