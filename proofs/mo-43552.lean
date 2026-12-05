import OMAStatements.S_mo_43552
import Mathlib

namespace OMA.P_mo_43552

open Polynomial OMA.S_mo_43552

private lemma quartic_eval (R r : ℝ) (p d : Vec) (t : ℝ) :
    (quartic R r p d).eval t =
      (dot (atParam p d t) (atParam p d t) + R ^ 2 - r ^ 2) ^ 2 -
        4 * R ^ 2 * ((atParam p d t).x ^ 2 + (atParam p d t).y ^ 2) := by
  simp only [quartic, dot, atParam, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

private lemma quartic_ne_zero (R r : ℝ) (p d : Vec) (hd : 0 < dot d d) :
    quartic R r p d ≠ 0 := by
  intro h0
  have hc : (quartic R r p d).coeff 4 = 0 := by rw [h0, coeff_zero]
  simp only [quartic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc
  norm_num at hc
  nlinarith

private lemma eval_quartic_eq_zero_iff {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (p d : Vec) (t : ℝ) :
    (quartic R r p d).eval t = 0 ↔ onTorus R r (atParam p d t) := by
  rw [quartic_eval]
  set q := atParam p d t
  set ρ := Real.sqrt (q.x ^ 2 + q.y ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = q.x ^ 2 + q.y ^ 2 := Real.sq_sqrt (by positivity)
  have hA_pos : 0 < dot q q + R ^ 2 - r ^ 2 := by
    have hdot_nn : 0 ≤ dot q q := by
      unfold dot; nlinarith [sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
    nlinarith
  have hR_pos : 0 < R := lt_trans hr hrR
  have hB_nn : 0 ≤ 2 * R * ρ := by positivity
  have hdot_eq : dot q q = ρ ^ 2 + q.z ^ 2 := by
    unfold dot; linarith [hρ_sq]
  unfold onTorus
  constructor
  · intro h
    have hsq : (dot q q + R ^ 2 - r ^ 2) ^ 2 = (2 * R * ρ) ^ 2 := by
      have : 4 * R ^ 2 * (q.x ^ 2 + q.y ^ 2) = (2 * R * ρ) ^ 2 := by
        rw [← hρ_sq]; ring
      linarith
    have heq : dot q q + R ^ 2 - r ^ 2 = 2 * R * ρ := by
      nlinarith
    nlinarith [hdot_eq]
  · intro h
    have heq : dot q q + R ^ 2 - r ^ 2 = 2 * R * ρ := by
      nlinarith [hdot_eq]
    rw [heq, ← hρ_sq]
    ring

private lemma mayHit_of_onTorus {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {p d : Vec} (hd : 0 < dot d d) {t : ℝ} (ht : onTorus R r (atParam p d t)) :
    mayHit R r p d := by
  set q := atParam p d t
  set ρ := Real.sqrt (q.x ^ 2 + q.y ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = q.x ^ 2 + q.y ^ 2 := Real.sq_sqrt (by positivity)
  unfold onTorus at ht
  have hqz : |q.z| ≤ r := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ρ - R)]
  have hρ_le : ρ ≤ R + r := by
    nlinarith [sq_nonneg q.z]
  have hdot_le : dot q q ≤ (R + r) ^ 2 := by
    have hdot_eq : dot q q = ρ ^ 2 + q.z ^ 2 := by unfold dot; linarith [hρ_sq]
    nlinarith
  have hquad : dot q q = dot d d * t ^ 2 + 2 * dot p d * t + dot p p := by
    simp only [q, dot, atParam]; ring
  set a := dot d d
  set b := dot p d
  set disc := b ^ 2 - a * (dot p p - (R + r) ^ 2)
  have hsq_le : (a * t + b) ^ 2 ≤ disc := by
    have : a * dot q q ≤ a * (R + r) ^ 2 := mul_le_mul_of_nonneg_left hdot_le hd.le
    nlinarith [hquad]
  have hdisc_nn : 0 ≤ disc := le_trans (sq_nonneg _) hsq_le
  refine ⟨hdisc_nn, ?_⟩
  have habs_le : |a * t + b| ≤ Real.sqrt disc := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hident : a * p.z - b * d.z = a * q.z - (a * t + b) * d.z := by
    simp only [q, atParam]; ring
  rw [hident]
  calc |a * q.z - (a * t + b) * d.z|
      ≤ |a * q.z| + |(a * t + b) * d.z| := abs_sub _ _
    _ = a * |q.z| + |a * t + b| * |d.z| := by
        rw [abs_mul, abs_mul, abs_of_pos hd]
    _ ≤ a * r + |d.z| * Real.sqrt disc := by
        have h1 : a * |q.z| ≤ a * r := mul_le_mul_of_nonneg_left hqz hd.le
        have h2 : |a * t + b| * |d.z| ≤ Real.sqrt disc * |d.z| :=
          mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
        linarith

end OMA.P_mo_43552

open Polynomial OMA.S_mo_43552 OMA.P_mo_43552 in
theorem OMA.solution : type_of% @OMA.S_mo_43552.main := by
  intro R r hr hrR p d hd ray
  ext t
  unfold hits
  by_cases hmay : mayHit R r p d
  · rw [if_pos hmay]
    simp only [Set.mem_ofPred_eq, mem_roots (quartic_ne_zero R r p d hd), IsRoot]
    rw [eval_quartic_eq_zero_iff hr hrR p d t]
  · rw [if_neg hmay]
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    intro ht
    exact absurd (mayHit_of_onTorus hr hrR hd ht) hmay
