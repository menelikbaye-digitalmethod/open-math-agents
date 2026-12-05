import OMAReductions.R_Erdos396_erdos_396_R7
import Mathlib

-- Original proof: @futurum-dev. Shorter proof: @g527727372.
-- Sum valuations directly at the selected prime, then apply Legendre's formula.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7.H1 := by
  intro k n hkn h
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  rw [← Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  haveI := Fact.mk hp
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod_apply (fun i hi => by
      have := Finset.mem_range.mp hi
      omega)]
  simp_rw [Nat.factorization_def _ hp]
  rcases Nat.lt_or_ge n p with hnp | hpn
  · exact (Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt (by have := Finset.mem_range.mp hi; omega)
        (by omega)))).le.trans (Nat.zero_le _)
  · have hkey := sub_one_mul_padicValNat_choose_eq_sub_sum_digits
      (p := p) (k := n) (n := 2 * n) (by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at hkey
    have hh := h p hp hpn
    apply Nat.le_of_mul_le_mul_left (c := p - 1) _ (Nat.sub_pos_of_lt hp.one_lt)
    rw [hkey]
    omega
