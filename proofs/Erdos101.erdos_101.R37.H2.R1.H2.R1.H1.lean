import OMAReductions.R_Erdos101_erdos_101_R37_H2_R1_H2_R1
import Mathlib
namespace OMAProof98713H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R37_H2_R1_H2_R1.H1 := by
  intro α n S w hα hn hS hw hsum
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ)) (fun x => (w x : ℝ))
  have h1 : ∑ x ∈ S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ)), (w x : ℝ) ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) * n := by
    calc _ ≤ ∑ _x ∈ S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ)), (n : ℝ) :=
          Finset.sum_le_sum (fun x hx => by exact_mod_cast hw x (Finset.mem_filter.mp hx).1)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ S.filter (fun x => ¬ (α / 2) * (n : ℝ) ≤ (w x : ℝ)), (w x : ℝ) ≤
      ((S.filter (fun x => ¬ (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) * ((α / 2) * n) := by
    calc _ ≤ ∑ _x ∈ S.filter (fun x => ¬ (α / 2) * (n : ℝ) ≤ (w x : ℝ)), ((α / 2) * (n : ℝ)) :=
          Finset.sum_le_sum (fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((S.filter (fun x => ¬ (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have h4 : ((S.filter (fun x => ¬ (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) * ((α / 2) * n) ≤
      (n : ℝ) ^ 2 * ((α / 2) * n) := mul_le_mul_of_nonneg_right (h3.trans hS) (by positivity)
  have h5 : (α / 2) * (n : ℝ) ^ 2 * n ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) * n := by
    linarith
  exact le_of_mul_le_mul_right h5 hn'

end OMAProof98713H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R1_H2_R1.H1 := OMAProof98713H1.main
