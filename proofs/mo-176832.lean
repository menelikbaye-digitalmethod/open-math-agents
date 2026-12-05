import OMAStatements.S_mo_176832
import Mathlib
open OMA.S_mo_176832
 theorem OMA.solution : type_of% @OMA.S_mo_176832.main := by
  rintro ⟨P, hP, hinv⟩
  have hc : coord 1 ≠ 0 := by
    apply (map_ne_zero_iff _ (IsFractionRing.injective Pol F)).2
    exact MvPolynomial.X_ne_zero _
  have he := hinv (MvPolynomial.X 0) (MvPolynomial.X 1) hc (by
    simp [moved, coord])
  have hzero : P (1 : F) = 0 := by
    have he' : P (coord 0 / coord 1 + 1) = P (coord 0 / coord 1) := by
      simpa [moved, coord, add_div, div_self hc] using he
    calc
      P (1 : F) = P (coord 0 / coord 1 + 1) - P (coord 0 / coord 1) := by
        rw [map_add]
        ring
      _ = 0 := by rw [he']; ring
  have hone : (1 : ℚ) = 0 := by
    calc
      (1 : ℚ) = P (1 : F) := hP.symm
      _ = 0 := hzero
  exact one_ne_zero hone
