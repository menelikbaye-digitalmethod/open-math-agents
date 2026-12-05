import OMAStatements.S_mo_227711
import Mathlib

open OMA.S_mo_227711

namespace OMA.P_mo_227711

private lemma card_signs (n : ℕ) : (signs n).card = 2 ^ n := by
  simp [signs]

private lemma entropy_eq_of_injOn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hinj : Set.InjOn M.mulVec (signs n : Set (Fin n → ℤ))) :
    entropy M = (n : ℝ) := by
  have hcard : (signs n).card = 2 ^ n := card_signs n
  have hprob : ∀ y ∈ (signs n).image M.mulVec, prob M y = 1 / (2 : ℝ) ^ n := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v₀, hv₀, rfl⟩
    have hfilt : (signs n).filter (fun v => M.mulVec v = M.mulVec v₀) = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hmv⟩
        exact hinj hv hv₀ hmv
      · rintro rfl
        exact ⟨hv₀, rfl⟩
    simp [prob, hfilt]
  have hlog : Real.logb 2 (1 / (2 : ℝ) ^ n) = -(n : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Real.logb_div one_ne_zero h2pos.ne', Real.logb_one, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have himg_card : ((signs n).image M.mulVec).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  unfold entropy
  rw [Finset.sum_congr rfl (fun y hy => by rw [hprob y hy, hlog])]
  rw [Finset.sum_const, himg_card, nsmul_eq_mul]
  have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n by push_cast; rfl]
  rw [← mul_assoc, mul_one_div_cancel h2ne, one_mul, neg_neg]

private lemma mulVec_injective_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hdet : M.det ≠ 0) : Function.Injective M.mulVec := by
  intro v w h
  have h0 : M.mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have h1 : M.det • (v - w) = 0 := by
    calc
      M.det • (v - w) = (M.det • (1 : Matrix (Fin n) (Fin n) ℤ)).mulVec (v - w) := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.adjugate * M).mulVec (v - w) := by
        rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec (v - w)) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [h0, Matrix.mulVec_zero]
  ext i
  have hi : M.det * (v i - w i) = 0 := congrFun h1 i
  have hsub : v i - w i = 0 := (mul_eq_zero.mp hi).resolve_left hdet
  exact sub_eq_zero.mp hsub

private def M5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1,  1,  1,  1, -1;
      1, -1,  1,  1, -1;
      1,  1, -1,  1, -1;
      1,  1,  1, -1, -1;
      1,  1,  1, -1, -1]

private lemma M5_isSign : IsSign M5 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [M5]

private lemma M5_det : M5.det = 0 := by
  apply Matrix.det_zero_of_row_eq (show (3 : Fin 5) ≠ 4 by decide)
  ext j
  fin_cases j <;> rfl

private lemma M5_injOn : Set.InjOn M5.mulVec (signs 5 : Set (Fin 5 → ℤ)) := by
  intro v hv w hw h
  have hv' : ∀ i : Fin 5, v i = -1 ∨ v i = 1 := by
    intro i
    have := (Fintype.mem_piFinset.mp hv) i
    simpa using this
  have hw' : ∀ i : Fin 5, w i = -1 ∨ w i = 1 := by
    intro i
    have := (Fintype.mem_piFinset.mp hw) i
    simpa using this
  have h0 : -v 0 + v 1 + v 2 + v 3 - v 4 = -w 0 + w 1 + w 2 + w 3 - w 4 := by
    have := congrFun h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, M5] at this
    linarith
  have h1 : v 0 - v 1 + v 2 + v 3 - v 4 = w 0 - w 1 + w 2 + w 3 - w 4 := by
    have := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, M5] at this
    linarith
  have h2 : v 0 + v 1 - v 2 + v 3 - v 4 = w 0 + w 1 - w 2 + w 3 - w 4 := by
    have := congrFun h 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, M5] at this
    linarith
  have h3 : v 0 + v 1 + v 2 - v 3 - v 4 = w 0 + w 1 + w 2 - w 3 - w 4 := by
    have := congrFun h 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, M5] at this
    linarith
  have hv0 := hv' 0; have hv4 := hv' 4
  have hw0 := hw' 0; have hw4 := hw' 4
  have e0 : v 0 = w 0 := by omega
  have e1 : v 1 = w 1 := by omega
  have e2 : v 2 = w 2 := by omega
  have e3 : v 3 = w 3 := by omega
  have e4 : v 4 = w 4 := by omega
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

end OMA.P_mo_227711

theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  constructor
  · intro n M _ hdet
    exact OMA.P_mo_227711.entropy_eq_of_injOn M
      ((OMA.P_mo_227711.mulVec_injective_of_det_ne_zero M hdet).injOn)
  · exact ⟨OMA.P_mo_227711.M5, OMA.P_mo_227711.M5_isSign, OMA.P_mo_227711.M5_det,
      by simpa using OMA.P_mo_227711.entropy_eq_of_injOn OMA.P_mo_227711.M5 OMA.P_mo_227711.M5_injOn⟩
