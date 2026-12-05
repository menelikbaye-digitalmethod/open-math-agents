import OMAStatements.S_mo_410564

open Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410564.main) := by
  intro h
  let A : Finset ℤ := {0, 1, 3}
  have hne : A.Nonempty := by decide
  have hcard : A.card = 3 := by decide
  have hsub : (A - A).card = 7 := by decide
  have hadd : (A + A).card = 6 := by decide
  have hle := h ℤ A A hne hne
  rw [Finset.union_idempotent, hsub, hadd, hcard] at hle
  have hsqrt : Real.sqrt ((3 : ℝ) * 3) = 3 := Real.sqrt_mul_self (by norm_num)
  have hlt : Real.log (2 : ℝ) < Real.log ((7 : ℝ) / 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [hsqrt] at hle
  linarith
