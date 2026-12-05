import OMAStatements.S_mo_277609
import Mathlib
open OMA.S_mo_277609 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277609.main) := by
  intro H
  have m (v : Fin 2 → P) : (!![X, 0; 0, 1] : Mat P).mulVec v = ![X * v 0, v 1] := by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have dc (z : K) (A : Mat P) : (chart z A).det = aeval z A.det := by simp [chart, Matrix.det_fin_two]
  have d (z : K) (A : Mat P) (h : IsUnit A.det) : (chart z A).det ≠ 0 ∧ (chart z A).det.intDegree = 0 := by
    obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.1 h
    rw [dc, ← he, aeval_C]
    exact ⟨by simpa using hr.ne_zero, RatFunc.intDegree_C r⟩
  obtain ⟨A, B, ha, hb, c, hc, e⟩ := H _ (fun v w h => funext fun i => by
      rw [m, m] at h; fin_cases i; simpa [X_ne_zero] using congrFun h 0; simpa using congrFun h 1)
    (Set.ext fun v => ⟨by rintro ⟨w, rfl⟩; simp [m, kerSections], fun hv => by
      obtain ⟨p, hp⟩ := X_dvd_iff.2 (show (v 0).coeff 0 = 0 by rwa [coeff_zero_eq_eval_zero])
      exact ⟨![p, v 1], by rw [m]; ext i; fin_cases i <;> simp [hp]⟩⟩)
  have := congrArg RatFunc.intDegree (congrArg Matrix.det e)
  rw [Matrix.det_mul, Matrix.det_smul, dc] at this
  simp only [Matrix.det_fin_two_of, Fintype.card_fin, pow_two] at this
  obtain ⟨hA, dA⟩ := d _ A ha; obtain ⟨hB, dB⟩ := d _ B hb
  simp only [mul_one, mul_zero, sub_zero, aeval_X] at this
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero hA, RatFunc.intDegree_X, dA, RatFunc.intDegree_mul (mul_ne_zero hc hc) hB, RatFunc.intDegree_mul hc hc, dB] at this
  omega
