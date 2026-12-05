import OMAStatements.S_mo_230895

namespace OMA.P_mo_230895

open OMA.S_mo_230895 Polynomial

/-- Explicit expansion of the characteristic polynomial of a `3 × 3` real matrix. -/
private lemma charpoly_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly =
      X ^ 3 - C (A 0 0 + A 1 1 + A 2 2) * X ^ 2 +
      C ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
         (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
         (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * X -
      C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue, ite_true, ite_false, zero_sub,
    map_add, map_sub, map_mul,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

/-- Extract entry positivity from strict total positivity. -/
private lemma entry_pos_of_stp {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsStrictlyTotallyPositive A) (i j : Fin 3) : 0 < A i j := by
  have h1 := h 1 (fun _ => i) (fun _ => j)
    (fun a b hab => absurd hab (by omega))
    (fun a b hab => absurd hab (by omega))
  simpa [Matrix.det_unique] using h1

/-- Extract a `2 × 2` minor's positivity from strict total positivity. -/
private lemma minor2_pos_of_stp {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsStrictlyTotallyPositive A) {i₁ i₂ j₁ j₂ : Fin 3} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    0 < A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ := by
  let r : Fin 2 → Fin 3 := ![i₁, i₂]
  let c : Fin 2 → Fin 3 := ![j₁, j₂]
  have hr : StrictMono r := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [r]
  have hc : StrictMono c := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [c]
  have h2 := h 2 r c hr hc
  rw [Matrix.det_fin_two] at h2
  simpa [r, c] using h2

/-- Extract `1 × 1` principal minor `> 1` from `InSetS`. -/
private lemma diag_gt_one_of_inSetS {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : InSetS A) (i : Fin 3) : 1 < A i i := by
  have h1 := h.2.1 1 (fun _ => i) (by decide) (by decide)
    (fun a b hab => absurd hab (by omega))
  simpa [Matrix.det_unique] using h1

/-- Extract `2 × 2` principal minor `> 1` from `InSetS`. -/
private lemma pminor2_gt_one_of_inSetS {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : InSetS A) {i₁ i₂ : Fin 3} (hi : i₁ < i₂) :
    1 < A i₁ i₁ * A i₂ i₂ - A i₁ i₂ * A i₂ i₁ := by
  let r : Fin 2 → Fin 3 := ![i₁, i₂]
  have hr : StrictMono r := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [r]
  have h2 := h.2.1 2 r (by decide) (by decide) hr
  rw [Matrix.det_fin_two] at h2
  simpa [r] using h2

/-- Main obstruction: no `A ∈ S` can have trace `23/6` and sum of `2 × 2` principal minors `25/6`. -/
private lemma no_matrix_with_2_3_2_1_3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hS : InSetS A)
    (he1 : A 0 0 + A 1 1 + A 2 2 = 23 / 6)
    (he2 : (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
           (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
           (A 1 1 * A 2 2 - A 1 2 * A 2 1) = 25 / 6) : False := by
  have hstp := hS.1
  have hdet : A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 -
      A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
      A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 = 1 := by
    have h := hS.2.2
    rw [Matrix.det_fin_three] at h
    linarith
  set a := A 0 0
  set b := A 1 1
  set c := A 2 2
  set m12 := A 0 0 * A 1 1 - A 0 1 * A 1 0
  set m13 := A 0 0 * A 2 2 - A 0 2 * A 2 0
  set m23 := A 1 1 * A 2 2 - A 1 2 * A 2 1
  have ha1 : 1 < a := diag_gt_one_of_inSetS hS 0
  have hb1 : 1 < b := diag_gt_one_of_inSetS hS 1
  have hc1 : 1 < c := diag_gt_one_of_inSetS hS 2
  have hm12 : 1 < m12 := pminor2_gt_one_of_inSetS hS (by decide : (0 : Fin 3) < 1)
  have hm23 : 1 < m23 := pminor2_gt_one_of_inSetS hS (by decide : (1 : Fin 3) < 2)
  have ha01 := entry_pos_of_stp hstp 0 1
  have ha02 := entry_pos_of_stp hstp 0 2
  have ha10 := entry_pos_of_stp hstp 1 0
  have ha12 := entry_pos_of_stp hstp 1 2
  have ha20 := entry_pos_of_stp hstp 2 0
  have ha21 := entry_pos_of_stp hstp 2 1
  have hmin1 : 0 < A 0 1 * A 1 2 - A 0 2 * A 1 1 :=
    minor2_pos_of_stp hstp (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)
  have hmin2 : 0 < A 1 0 * A 2 1 - A 1 1 * A 2 0 :=
    minor2_pos_of_stp hstp (by decide : (1 : Fin 3) < 2) (by decide : (0 : Fin 3) < 1)
  -- Polynomial identity #1 (around index 0)
  have hid1 : 0 < a * (a * c + b * c - m13 - m23) + 1 - m12 * c := by
    have hpol : a * (a * c + b * c - m13 - m23) + 1 - m12 * c =
        A 2 1 * A 0 2 * A 1 0 + A 2 0 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) +
        A 0 0 * A 0 2 * A 2 0 := by
      linear_combination -hdet
    rw [hpol]
    have t1 : 0 < A 2 1 * A 0 2 * A 1 0 := mul_pos (mul_pos ha21 ha02) ha10
    have t2 : 0 < A 2 0 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) := mul_pos ha20 hmin1
    have t3 : 0 < A 0 0 * A 0 2 * A 2 0 := mul_pos (mul_pos (by linarith : 0 < A 0 0) ha02) ha20
    linarith
  -- Polynomial identity #2 (around index 2)
  have hid2 : 0 < c * (a * c + a * b - m13 - m12) + 1 - m23 * a := by
    have hpol : c * (a * c + a * b - m13 - m12) + 1 - m23 * a =
        A 0 1 * A 2 0 * A 1 2 + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) +
        A 2 2 * A 2 0 * A 0 2 := by
      linear_combination -hdet
    rw [hpol]
    have t1 : 0 < A 0 1 * A 2 0 * A 1 2 := mul_pos (mul_pos ha01 ha20) ha12
    have t2 : 0 < A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := mul_pos ha02 hmin2
    have t3 : 0 < A 2 2 * A 2 0 * A 0 2 := mul_pos (mul_pos (by linarith : 0 < A 2 2) ha20) ha02
    linarith
  -- Unified bound on s = min(a, c), t = max(a, c)
  have hst : ∃ s t : ℝ, 1 < s ∧ s ≤ t ∧ s + t < 17 / 6 ∧
      s * (19 / 6 - (23 / 6 - t) * t) + (t - 1) < 0 := by
    rcases le_total a c with hac | hca
    · refine ⟨a, c, ha1, hac, by linarith, ?_⟩
      have h1 : m12 * (a - c) ≤ a - c := by nlinarith only [hm12, hac]
      have h2 : a * (25 / 6) < a * (a * c + b * c) + 1 + m12 * (a - c) := by
        rw [← he2]; linarith only [hid1]
      have h3 : a * c + b * c = (23 / 6 - c) * c := by
        have : a + b = 23 / 6 - c := by linarith only [he1]
        linear_combination c * this
      rw [h3] at h2
      linarith only [h1, h2]
    · refine ⟨c, a, hc1, hca, by linarith, ?_⟩
      have h1 : m23 * (c - a) ≤ c - a := by nlinarith only [hm23, hca]
      have h2 : c * (25 / 6) < c * (a * c + a * b) + 1 + m23 * (c - a) := by
        rw [← he2]; linarith only [hid2]
      have h3 : a * c + a * b = (23 / 6 - a) * a := by
        have : b + c = 23 / 6 - a := by linarith only [he1]
        linear_combination a * this
      rw [h3] at h2
      linarith only [h1, h2]
  rcases hst with ⟨s, t, hs1, hst_le, hsum_lt, hneg⟩
  have hq_neg : 19 / 6 - (23 / 6 - t) * t < 0 := by
    nlinarith only [hs1, hst_le, hneg]
  rcases le_or_gt t (17 / 12 : ℝ) with ht_lo | ht_hi
  · -- Case 1: 1 < t ≤ 17/12 < 3/2
    have hP_neg : t * (19 / 6 - (23 / 6 - t) * t) + (t - 1) < 0 := by
      nlinarith only [hst_le, hq_neg, hneg]
    have hP_pos : 0 < (t - 2) * (t - 3 / 2) * (t - 1 / 3) := by
      have h1 : t - 2 < 0 := by linarith only [ht_lo]
      have h2 : t - 3 / 2 < 0 := by linarith only [ht_lo]
      have h3 : 0 < t - 1 / 3 := by linarith only [hs1, hst_le]
      exact mul_pos (mul_pos_of_neg_of_neg h1 h2) h3
    have hP_eq : t * (19 / 6 - (23 / 6 - t) * t) + (t - 1) =
        (t - 2) * (t - 3 / 2) * (t - 1 / 3) := by ring
    linarith only [hP_neg, hP_pos, hP_eq]
  · -- Case 2: 17/12 < t < 11/6
    have hQ_neg : (17 / 6 - t) * (19 / 6 - (23 / 6 - t) * t) + (t - 1) < 0 := by
      nlinarith only [hsum_lt, hq_neg, hneg]
    set u : ℝ := t - 3 / 2
    have hu_lt : u < 1 / 3 := by simp only [u]; linarith only [hs1, hsum_lt]
    have hQ_eq : (17 / 6 - t) * (19 / 6 - (23 / 6 - t) * t) + (t - 1) =
        (11 / 6 : ℝ) * (u + 2 / 33) ^ 2 + 29 / 594 + (1 / 3 - u) * u ^ 2 := by
      simp only [u]; ring
    have hQ_pos : 0 < (11 / 6 : ℝ) * (u + 2 / 33) ^ 2 + 29 / 594 + (1 / 3 - u) * u ^ 2 := by
      have hsq1 : 0 ≤ (u + 2 / 33) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (1 / 3 - u) * u ^ 2 := mul_nonneg (by linarith only [hu_lt]) (sq_nonneg _)
      linarith only [hsq1, hsq2]
    linarith only [hQ_neg, hQ_eq, hQ_pos]

end OMA.P_mo_230895

open OMA.S_mo_230895 OMA.P_mo_230895 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230895.main) := by
  intro h
  obtain ⟨A, hS, hcp⟩ := h 2 (3 / 2) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htarget : (X - C (2 : ℝ)) * (X - C (3 / 2 : ℝ)) * (X - C (1 / 3 : ℝ)) =
      X ^ 3 - C (23 / 6 : ℝ) * X ^ 2 + C (25 / 6 : ℝ) * X - C (1 : ℝ) := by
    have h23 : C (23 / 6 : ℝ) = C 2 + C (3 / 2) + C (1 / 3) := by
      rw [← map_add, ← map_add]; norm_num
    have h25 : C (25 / 6 : ℝ) = C 2 * C (3 / 2) + C 2 * C (1 / 3) + C (3 / 2) * C (1 / 3) := by
      simp only [← map_mul, ← map_add]; norm_num
    have h1 : C (1 : ℝ) = C 2 * C (3 / 2) * C (1 / 3) := by
      simp only [← map_mul]; norm_num
    rw [h23, h25, h1]
    ring
  have hA := charpoly_fin3 A
  have heq : X ^ 3 - C (A 0 0 + A 1 1 + A 2 2) * X ^ 2 +
      C ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
         (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
         (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * X - C A.det =
      X ^ 3 - C (23 / 6 : ℝ) * X ^ 2 + C (25 / 6 : ℝ) * X - C (1 : ℝ) := by
    rw [← hA, hcp, htarget]
  have hc2 := congr_arg (fun p : ℝ[X] => p.coeff 2) heq
  have hc1 := congr_arg (fun p : ℝ[X] => p.coeff 1) heq
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2 hc1
  norm_num at hc2 hc1
  exact no_matrix_with_2_3_2_1_3 A hS (by linarith) (by linarith)
