import OMAStatements.S_oeis_a115047
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# A115047: the divisibility claim fails at p = 3

Here `b 0 = 1`, so `3` does not divide `b (3 - 3)`. Shortened from the previously
accepted proof by removing the lemmas the disproof does not use.

Source: https://oeis.org/A115047
-/

open OMA.S_oeis_a115047

namespace OMA.A115047

lemma first_term : b 0 = 1 := by rw [b]; simp

end OMA.A115047

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a115047.main) := by
  intro h
  have bad := h 3 (by decide) (by decide)
  norm_num [OMA.A115047.first_term] at bad
