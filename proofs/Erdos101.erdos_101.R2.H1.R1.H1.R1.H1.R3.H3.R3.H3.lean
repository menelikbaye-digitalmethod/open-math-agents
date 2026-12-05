import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R3

open MvPolynomial

namespace OMAHelper

private theorem tdeg_le {R : Type*} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : ∀ m ∈ p.support, m.degree ≤ B) : p.totalDegree ≤ B := Finset.sup_le h

private theorem tdeg_pderiv_le {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n)
    (q : MvPolynomial (Fin n) R) : (pderiv i q).totalDegree ≤ q.totalDegree := by
  apply tdeg_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ q.support := by
    rw [mem_support_iff]; intro h; rw [h, zero_mul] at hm; exact hm rfl
  have := le_totalDegree h1
  change (m + Finsupp.single i 1).degree ≤ _ at this
  rw [map_add, Finsupp.degree_single] at this
  omega

end OMAHelper


-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R3.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R3.H3.R3
-- Credit: @<handle>
-- H3 := ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R3.H3 := by
  intro F
  exact OMAHelper.tdeg_pderiv_le 0 F
