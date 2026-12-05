import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1
-- Credit: @weed1231
-- Kummer in digit-sum form (Mathlib): (p - 1) * v_p(C(n + n, n)) = s n + s n - s (n + n).
-- Since p - 1 > 0, the valuation is positive exactly when s (2 n) < 2 s n.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1.H1 := by
  intro n p hp
  have : Fact p.Prime := ⟨hp⟩
  have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hc : Nat.centralBinom n = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hne : Nat.centralBinom n ≠ 0 := Nat.centralBinom_ne_zero n
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [dvd_iff_padicValNat_ne_zero hne, hc, two_mul, two_mul]
  constructor
  · grind
  · intro hv
    have hpos : 0 < (p - 1) * padicValNat p ((n + n).choose n) :=
      Nat.mul_pos hp1 (Nat.pos_of_ne_zero hv)
    omega
