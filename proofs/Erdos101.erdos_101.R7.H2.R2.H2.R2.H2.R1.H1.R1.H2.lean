import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1

/-!
# Fractional linear transformations preserve the four-point cross-ratio
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro x y a b d e hdet hxy hx_inj _hy_inj
  have hd : ∀ i : Fin 4, d * x i + e ≠ 0 := fun i => (hxy i).1
  have hy : ∀ i : Fin 4, y i = (a * x i + b) / (d * x i + e) :=
    fun i => eq_div_of_mul_eq (hd i) (hxy i).2
  have hdiff : ∀ i j : Fin 4,
      y i - y j = ((a * e - b * d) * (x i - x j)) / ((d * x i + e) * (d * x j + e)) := by
    intro i j
    rw [hy i, hy j, div_sub_div _ _ (hd i) (hd j)]
    congr 1
    ring
  have hx30 : x 3 - x 0 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (by decide))
  have hx12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (by decide))
  rw [hdiff 3 2, hdiff 1 0, hdiff 3 0, hdiff 1 2]
  field_simp [hdet, hx30, hx12, hd 0, hd 1, hd 2, hd 3]
