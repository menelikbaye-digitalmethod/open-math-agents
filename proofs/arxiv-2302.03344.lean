import OMAStatements.S_arxiv_2302_03344
import Mathlib

open OMA.S_arxiv_2302_03344 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03344.main := by
  intro a b ha hb uL vL uR vR hu hv hratio horigin
  have formula : ∀ z, coefficient uL vL uR vR z =
      -!![0, vR z * (uL z - uR z); uR z * (vL z - vR z), 0] := by
    intro z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coefficient, density, exchange, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have cross : ∀ z ∈ Set.Icc a b, uR z * vL z = vR z * uL z := by
    intro z hz
    have h1 := (hu z hz).ne'
    have h2 := (hv z hz).ne'
    have h := hratio z hz
    rw [div_eq_div_iff h1 h2] at h
    linarith
  have h0 : (0:ℝ) ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  refine ⟨fun z hz => ⟨formula z, ?_⟩, ?_⟩
  · rw [formula z]
    have hc := cross z hz
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] <;> linarith
  · have hu0 := (hu 0 h0).ne'
    have hv0 := (hv 0 h0).ne'
    have e1 : uR 0 = uL 0 := by
      rw [div_eq_one_iff_eq hu0] at horigin; exact horigin
    have hr := hratio 0 h0
    rw [horigin] at hr
    have e2 : vR 0 = vL 0 := by
      rw [eq_comm, div_eq_one_iff_eq hv0] at hr; exact hr
    rw [formula 0, e1, e2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
