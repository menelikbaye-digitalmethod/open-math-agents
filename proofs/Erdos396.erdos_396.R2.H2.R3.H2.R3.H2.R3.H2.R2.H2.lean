import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2
import Mathlib

/-!
`H2` of `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R2`: if a prime `p` divides `C(2n, n)`, then
`s_p(2n) < 2 s_p(n)`. Legendre/Kummer in Mathlib gives
`(p - 1) * v_p(C(n + n, n)) = s_p(n) + s_p(n) - s_p(n + n)`, and the left side is at least `1`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2.H2 := by
  intro p n hp hdvd
  have := Fact.mk hp
  have key := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hc : Nat.centralBinom n = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hv : 1 ≤ padicValNat p ((n + n).choose n) := by
    rw [← hc]
    exact one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero n) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 1 ≤ (p - 1) * padicValNat p ((n + n).choose n) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [two_mul, two_mul]
  omega
