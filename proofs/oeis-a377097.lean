import OMAStatements.S_oeis_a377097
import Mathlib

open PowerSeries

namespace A377097Aux

theorem low (A : PowerSeries ℚ) (h0 : constantCoeff A = 1) (h1 : coeff 1 A = 1) (m : ℕ) :
    coeff 0 (A ^ m) = 1 ∧ coeff 1 (A ^ m) = m ∧
    coeff 2 (A ^ m) = m * coeff 2 A + m * (m - 1) / 2 ∧
    coeff 3 (A ^ m) = m * coeff 3 A + m * (m - 1) * coeff 2 A + m * (m - 1) * (m - 2) / 6 := by
  have h0' : coeff 0 A = 1 := by rw [coeff_zero_eq_constantCoeff_apply]; exact h0
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    rw [pow_succ']
    simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, h0', h1, i0, i1, i2, i3]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

end A377097Aux

open A377097Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377097.main) := by
  rintro ⟨A, h0, h1, hc, hd, h3⟩
  have L5 := low A h0 h1 5
  have L7 := low A h0 h1 7
  have L8 := low A h0 h1 8
  have e1 := hc 1 le_rfl
  have e2 := hd 1 le_rfl
  have e3 := h3 1 le_rfl
  norm_num at e1 e2 e3
  rw [L5.2.2.1] at e1
  rw [L7.2.2.2, L8.2.2.2] at e2
  rw [L7.2.2.2] at e3
  norm_num at e1 e2 e3
  linarith
