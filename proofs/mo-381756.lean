import OMAStatements.S_mo_381756
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381756.main := by
  intro p n c k b hp hk hb
  haveI := Fact.mk hp
  simp only [OMA.S_mo_381756.forestChromatic]
  have h1 : (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) := by
    simp [sub_eq_add_neg]
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show c + (n-k) - c = n - k by omega, h1,
    Polynomial.coeff_X_add_C_pow, show n - (n-k) = k by omega, Nat.choose_symm hk]
  rw [← padicValNat_choose hk hb]
  congr 1
  simp [Int.natAbs_mul, Int.natAbs_pow]
