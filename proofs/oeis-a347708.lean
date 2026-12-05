import OMAStatements.S_oeis_a347708
import Mathlib

/-!
Disproof of the conjecture in A347708: at n = 3 the left side is 1 and the right side is
1 + 1 - 1 + 1 = 2. All four values are computed by kernel evaluation of the definitions.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347708.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  have e1 : OMA.S_oeis_a347708.a 3 = 1 := by decide +kernel
  have e2 : OMA.S_oeis_a347708.A347460 3 = 1 := by decide +kernel
  have e3 : OMA.S_oeis_a347708.A038548 3 = 1 := by decide +kernel
  have e4 : OMA.S_oeis_a347708.A072670 3 = 1 := by decide +kernel
  rw [e1, e2, e3, e4] at h3
  norm_num at h3
