import OMAStatements.S_mo_377460
import Mathlib

open scoped ComplexOrder

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def diag (A : M) : Prop := A 0 1 = 0 ∧ A 1 0 = 0
private noncomputable def q (A : M) : ℂ := by
  classical
  exact if diag A then A 0 0 else (A 0 0 + A 1 1) / 2

private theorem eq_diag (A B : M) (ha : diag A) (hb : ¬ diag B)
    (h : A * B = B * A) : A 0 0 = A 1 1 := by
  rcases ha with ⟨ha01, ha10⟩
  by_contra hne
  have h01 := congrArg (fun C : M => C 0 1) h
  have h10 := congrArg (fun C : M => C 1 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, ha01, ha10] at h01 h10
  apply hb
  constructor
  · have hz : (A 0 0 - A 1 1) * B 0 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  · have hz : (A 0 0 - A 1 1) * B 1 0 = 0 := by linear_combination -h10
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private theorem diag_add_left (A B : M) (ha : diag A) : diag (A+B) ↔ diag B := by
  rcases ha with ⟨ha01, ha10⟩
  simp [diag, Matrix.add_apply, ha01, ha10]

private theorem q_comm (A B : M) (h : A * B = B * A) : q (A+B) = q A + q B := by
  classical
  by_cases ha : diag A <;> by_cases hb : diag B
  · have hc := (diag_add_left A B ha).2 hb
    simp [q, ha, hb, hc, Matrix.add_apply]
  · have hc := mt (diag_add_left A B ha).1 hb
    have he := eq_diag A B ha hb h
    simp [q, ha, hb, hc, Matrix.add_apply, ← he]
    ring
  · have hc : ¬ diag (A+B) := by
      rw [add_comm]
      exact mt (diag_add_left B A hb).1 ha
    have he := eq_diag B A hb ha h.symm
    simp [q, ha, hb, hc, Matrix.add_apply, ← he]
    ring
  · by_cases hc : diag (A+B)
    · have hh : (A+B)*A = A*(A+B) := by rw [add_mul, mul_add, h]
      have he := eq_diag (A+B) A hc ha hh
      simp only [Matrix.add_apply] at he
      simp [q, ha, hb, hc, Matrix.add_apply]
      linear_combination he / 2
    · simp [q, ha, hb, hc, Matrix.add_apply]
      ring

private theorem q_smul (c : ℂ) (A : M) : q (c • A) = c * q A := by
  classical
  by_cases hc : c = 0
  · subst c
    simp [q, diag]
  · have he : diag (c • A) ↔ diag A := by
      simp [diag, Matrix.smul_apply, smul_eq_mul, hc]
    by_cases ha : diag A
    · simp [q, ha, he.mpr ha, Matrix.smul_apply, smul_eq_mul]
    · simp [q, ha, mt he.mp ha, Matrix.smul_apply, smul_eq_mul]
      ring

private theorem q_pos (A : M) (h : A.PosSemidef) : 0 ≤ q A := by
  classical
  have h0 : 0 ≤ A 0 0 := h.diag_nonneg
  have h1 : 0 ≤ A 1 1 := h.diag_nonneg
  by_cases ha : diag A
  · simpa [q, ha] using h0
  · rcases Complex.nonneg_iff.mp h0 with ⟨h0r, h0i⟩
    rcases Complex.nonneg_iff.mp h1 with ⟨h1r, h1i⟩
    have h0e : A 0 0 = (↑(A 0 0).re : ℂ) := by
      apply Complex.ext <;> simp [← h0i]
    have h1e : A 1 1 = (↑(A 1 1).re : ℂ) := by
      apply Complex.ext <;> simp [← h1i]
    rw [q, if_neg ha, h0e, h1e]
    norm_cast
    positivity

private def D : M := !![1, 0; 0, -1]
private def E : M := !![0, 1; 0, 0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377460.main) := by
  intro h
  obtain ⟨L, hL⟩ := h 2 q q_smul q_pos q_comm
  have bad : q (D+E) ≠ q D + q E := by
    classical
    have hd : diag D := by simp [diag, D]
    have he : ¬ diag E := by simp [diag, E]
    have hde := mt (diag_add_left D E hd).mp he
    simp only [q, if_pos hd, if_neg he, if_neg hde, Matrix.add_apply]
    norm_num [D, E]
  apply bad
  rw [← hL, map_add, hL, hL]
