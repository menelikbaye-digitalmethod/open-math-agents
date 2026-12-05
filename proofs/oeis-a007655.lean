import OMAStatements.S_oeis_a007655
import Mathlib

/-!
Disproof for A007655. With the current OEIS offsets the third identity fails at n = 1:
A007654(2) = 3 (the terms start 0, 3, 48, ...), so A007655(2) = sqrt(3 * 4 / 12) = 1 and
(4 * A007655(2))^2 = 16, while A098301(3) = (T(3, 7) - 1) / 6 = (1351 - 1) / 6 = 225.
(The identities hold with shifted indices, e.g. (4 * A007655(3))^2 = 56^2 = 3136 = A098301(4).)
-/

namespace OMA.P_oeis_a007655

open OMA.S_oeis_a007655

instance : DecidablePred IsA007654 := fun k => by unfold IsA007654; infer_instance

theorem A007654_two : A007654 2 = 3 := by
  have hc : Nat.count IsA007654 3 = 1 := by decide
  have h := Nat.nth_count (p := IsA007654) (n := 3) (by decide)
  rw [hc] at h
  exact h

theorem A007655_two : A007655 2 = 1 := by
  unfold A007655
  rw [A007654_two]
  decide

theorem A098301_three : A098301 3 = 225 := by
  unfold A098301
  have h3 : ((3 : ℕ) : ℤ) = 1 + 2 := by norm_num
  rw [h3, Polynomial.Chebyshev.T_add_two]
  simp [Polynomial.Chebyshev.T_two]

end OMA.P_oeis_a007655

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007655.main) := by
  intro h
  have h3 := (h 1 le_rfl).2.2
  rw [show (1 : ℕ) + 1 = 2 from rfl, show 2 * (1 : ℕ) + 1 = 3 from rfl,
    OMA.P_oeis_a007655.A007655_two, OMA.P_oeis_a007655.A098301_three] at h3
  norm_num at h3

