import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
Proof of `Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H2`:
the number of groups does not decrease from `2^(m-1)` to `2^m`.

This is the Lovász cancellation lemma `g n <= g (2 * n)` of the parent reduction
`Erdos1160.erdos_1160.R1`, applied to `n = 2^(m-1)`.
-/

namespace OMA.GTwoPowMonotone

open Erdos1160

theorem g_two_pow_mono (m : ℕ) (hm : 1 ≤ m) : g (2 ^ (m - 1)) ≤ g (2 ^ m) := by
  have h : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  simpa [h] using OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (m - 1))

end OMA.GTwoPowMonotone

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1.H2 :=
  fun m hm => OMA.GTwoPowMonotone.g_two_pow_mono m hm
