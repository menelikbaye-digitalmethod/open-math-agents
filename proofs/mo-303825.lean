import OMAStatements.S_mo_303825
import Mathlib

-- Problem: Problem with the vertices of a convex quadrilateral on integer lattice (MathOverflow 303825)
-- Credit: @yhay81
--
-- Label the vertices A, B, C, D so that the diagonals meet at O = (1-s)A + sC = (1-t)B + tD.
-- One of the four parallelogram points A + C - B, B + D - C, B + D - A, A + C - D lies in the
-- quadrilateral (which one depends on t <= s or s <= t, and s + t <= 1 or not); e.g. for
-- t <= s, s + t <= 1: A + C - B = ((s-t) A + (1-s-t) C + t D) / (1-t). If P = A + C - B is in the
-- quadrilateral then A + B + C + D = P + 2 B + D (the comment of fedja on the source page).

namespace OMA.P303825

open OMA.S_mo_303825

theorem key {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {A B C D : ℝ × ℝ} (hA : A ∈ S) (hC : C ∈ S)
    (hD : D ∈ S) {s t : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hst : s + t ≤ 1)
    (h1 : (1 - s) * A.1 + s * C.1 = (1 - t) * B.1 + t * D.1)
    (h2 : (1 - s) * A.2 + s * C.2 = (1 - t) * B.2 + t * D.2) : A + C - B ∈ S := by
  have ht1 : 0 < 1 - t := by linarith
  have hw : ∑ i : Fin 3, ![(s - t) / (1 - t), (1 - s - t) / (1 - t), t / (1 - t)] i = 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  have hmem := hS.sum_mem (t := Finset.univ)
    (w := ![(s - t) / (1 - t), (1 - s - t) / (1 - t), t / (1 - t)]) (z := ![A, C, D])
    (by
      intro i _
      fin_cases i
      · exact div_nonneg (by linarith) ht1.le
      · exact div_nonneg (by linarith) ht1.le
      · exact div_nonneg ht0 ht1.le)
    hw
    (by
      intro i _
      fin_cases i
      · exact hA
      · exact hC
      · exact hD)
  convert hmem using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination h1
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination h2

theorem toPlane_comb (p q r : ℤ × ℤ) : toPlane (p + q - r) = toPlane p + toPlane q - toPlane r := by
  ext <;> simp [toPlane]

end OMA.P303825

open OMA.P303825 OMA.S_mo_303825 in
theorem OMA.solution : type_of% @OMA.S_mo_303825.main := by
  intro x _ hx
  obtain ⟨σ, O, hO1, hO2⟩ := hx
  obtain ⟨a1, s, ha1, hs, has, hO1⟩ := hO1
  obtain ⟨a2, t, ha2, ht, hat, hO2⟩ := hO2
  obtain rfl : a1 = 1 - s := by linarith
  obtain rfl : a2 = 1 - t := by linarith
  have hconv : Convex ℝ (quad x) := convex_convexHull ℝ _
  have hmem : ∀ i, toPlane (x i) ∈ quad x := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have e1 : (1 - s) * (toPlane (x (σ 0))).1 + s * (toPlane (x (σ 2))).1 =
      (1 - t) * (toPlane (x (σ 1))).1 + t * (toPlane (x (σ 3))).1 := by
    have h1 := congrArg Prod.fst hO1
    have h2 := congrArg Prod.fst hO2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 h2
    rw [h1, h2]
  have e2 : (1 - s) * (toPlane (x (σ 0))).2 + s * (toPlane (x (σ 2))).2 =
      (1 - t) * (toPlane (x (σ 1))).2 + t * (toPlane (x (σ 3))).2 := by
    have h1 := congrArg Prod.snd hO1
    have h2 := congrArg Prod.snd hO2
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1 h2
    rw [h1, h2]
  have hsum : ∑ i, x i = x (σ 0) + x (σ 1) + x (σ 2) + x (σ 3) := by
    rw [← Equiv.sum_comp σ x, Fin.sum_univ_four]
  rcases le_total t s with hts | hst
  · rcases le_total (s + t) 1 with h | h
    · refine ⟨x (σ 0) + x (σ 2) - x (σ 1), x (σ 1), x (σ 3), ?_, hmem _, hmem _, 1, 2, 1, ?_⟩
      · rw [toPlane_comb]
        exact key hconv (hmem (σ 0)) (hmem (σ 2)) (hmem (σ 3)) ht hts h e1 e2
      · rw [hsum]; abel
    · refine ⟨x (σ 1) + x (σ 3) - x (σ 2), x (σ 2), x (σ 0), ?_, hmem _, hmem _, 1, 2, 1, ?_⟩
      · rw [toPlane_comb]
        exact key hconv (hmem (σ 1)) (hmem (σ 3)) (hmem (σ 0)) (s := t) (t := 1 - s) (by linarith)
          (by linarith) (by linarith) (by linear_combination -e1) (by linear_combination -e2)
      · rw [hsum]; abel
  · rcases le_total (s + t) 1 with h | h
    · refine ⟨x (σ 1) + x (σ 3) - x (σ 0), x (σ 0), x (σ 2), ?_, hmem _, hmem _, 1, 2, 1, ?_⟩
      · rw [toPlane_comb]
        exact key hconv (hmem (σ 1)) (hmem (σ 3)) (hmem (σ 2)) (s := t) (t := s) hs hst (by linarith)
          (by linear_combination -e1) (by linear_combination -e2)
      · rw [hsum]; abel
    · refine ⟨x (σ 0) + x (σ 2) - x (σ 3), x (σ 3), x (σ 1), ?_, hmem _, hmem _, 1, 2, 1, ?_⟩
      · rw [toPlane_comb]
        exact key hconv (hmem (σ 0)) (hmem (σ 2)) (hmem (σ 1)) (s := s) (t := 1 - t) (by linarith)
          (by linarith) (by linarith) (by linear_combination e1) (by linear_combination e2)
      · rw [hsum]; abel
