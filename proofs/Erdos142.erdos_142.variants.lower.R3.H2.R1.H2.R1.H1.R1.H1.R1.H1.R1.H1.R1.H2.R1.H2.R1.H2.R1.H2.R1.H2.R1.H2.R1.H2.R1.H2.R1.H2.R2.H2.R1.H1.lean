import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-! A signed weighted mean selects one chart from a finite atlas. Its locally
Lipschitz kernel extends across the boundary of the quarter-ball because its
support lies in the three-sixteenths cube. This specializes OpenAI’s chart
localization to the registry coordinates in Thomas Fredrickson’s port. -/
namespace Erdos142Atlas
open Real Set MvPolynomial
open scoped BigOperators Pointwise NNReal

theorem global_kernel {d : ℕ} {b : (Fin d → ℝ) → ℝ} {L : ℝ≥0}
    (hb : ∀ z, b z ∈ Icc 0 1) (hs : ∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 3/16)
    (hl : LipschitzOnWith L b (Metric.ball 0 (1/4))) : LipschitzWith (L+16) b := by
  have ball (z : Fin d → ℝ) (hz : b z ≠ 0) : ‖z‖ ≤ 3/16 := by
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3/16)).mpr (hs z hz)
  have cross (x y : Fin d → ℝ) (hy : y ∉ Metric.ball 0 (1/4)) :
      dist (b x) (b y) ≤ ((L:ℝ)+16)*dist x y := by
    have hy' : 1/4 ≤ ‖y‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hy
    have by0 : b y = 0 := by by_contra h; linarith [ball y h]
    rw [by0,Real.dist_eq,sub_zero,abs_of_nonneg (hb x).1]
    by_cases hx : b x = 0
    · rw [hx];positivity
    have hxy := dist_triangle y x 0
    simp only [dist_zero_right,dist_comm y x] at hxy
    nlinarith [(hb x).2,ball x hx,mul_nonneg L.coe_nonneg (dist_nonneg : 0 ≤ dist x y)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (b x) (b y) ≤ ((L:ℝ)+16)*dist x y
  by_cases hx : x ∈ Metric.ball 0 (1/4)
  · by_cases hy : y ∈ Metric.ball 0 (1/4)
    · exact (hl.dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    · exact cross x y hy
  · simpa only [dist_comm (b y) (b x),dist_comm y x] using cross y x hx

theorem selectChart : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro N _ s y n hn hcount localAtlas G locals F p score globalAtlas
  have hsum : exp (-p) ≤ ∑ j, 𝔼 u, F u * G j u := by
    simpa only [Finset.mul_sum, Finset.expect_sum_comm] using score
  obtain ⟨j,good⟩ : ∃ j, exp (-p)/(n:ℝ) ≤ 𝔼 u, F u*G j u := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    by_contra! bad
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun (j : Fin n) (_ : j ∈ Finset.univ) => bad j)
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    rw [show (n:ℝ)*(exp (-p)/n) = exp (-p) by field_simp] at h
    linarith
  obtain ⟨d,w,P,b,L,hw,hi,degree,unit,supp,lip,cost,eval⟩ := locals j
  refine ⟨G j,⟨d,w,P,b,L+16,hw,hi,degree,unit,?_,global_kernel unit supp lip,?_,eval⟩,?_⟩
  · intro z hz i; linarith [supp z hz i]
  · have h := log_le_log (by positivity : 0 < 2+((L:ℝ)+16))
        (show 2+((L:ℝ)+16) ≤ (2+L)*17 by linarith [L.coe_nonneg])
    rw [log_mul (by positivity : (2+(L:ℝ)) ≠ 0) (by norm_num : (17:ℝ) ≠ 0)] at h
    change (d:ℝ)+log (2+((L:ℝ)+16)) ≤ y+16
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17)]
  · rw [show -(p+y) = -p-y by ring,exp_sub]
    exact (div_le_div_of_nonneg_left (exp_pos _).le (by exact_mod_cast hn) hcount).trans good
end Erdos142Atlas

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := Erdos142Atlas.selectChart
