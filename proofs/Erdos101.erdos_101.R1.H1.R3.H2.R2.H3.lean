import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2
-- Credit: @jaredwilder
-- H3 := ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H3 := by
  intro S
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((S.product S).image (fun pq => (pq.2 0-pq.1 0)/(pq.1 1-pq.2 1)))
  refine ⟨t,?_⟩
  intro p hp q hq he
  by_cases h : p 1 = q 1
  · ext i
    fin_cases i <;> simp_all
  · have ht' : t = (q 0-p 0)/(p 1-q 1) := (eq_div_iff (sub_ne_zero.mpr h)).mpr (by nlinarith [he])
    exact (ht (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,ht'.symm⟩)).elim
