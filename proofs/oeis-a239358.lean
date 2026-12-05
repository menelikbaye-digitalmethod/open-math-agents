import OMAStatements.S_oeis_a239358
import Mathlib

open OMA.S_oeis_a239358 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a239358.main) := by
  rintro ⟨hgf, hX⟩
  generalize a = f at hgf hX
  have h := hX 6 (by norm_num)
  have c := fun k => congrArg (coeff k) hgf
  have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4; have c5 := c 5; have c6 := c 6
  simp [mul_sub, mul_add, ← map_ofNat C, ← mul_assoc, mul_comm _ (C _), coeff_X, pow_succ] at c1 c2 c3 c4 c5 c6
  qify at h
  norm_num at h
  linarith
