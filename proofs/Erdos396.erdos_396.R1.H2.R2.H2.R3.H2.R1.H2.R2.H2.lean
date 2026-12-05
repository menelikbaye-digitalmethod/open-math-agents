import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2
import Mathlib

-- Credit (first proof): @futurum-dev
-- p^j ∣ n + 1 gives n % p^j = p^j - 1, so the j-th carry 2n/p^j - 2(n/p^j) = 2(n % p^j)/p^j is ≥ 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2.H2 := by
  intro p a n hp hn hdvd
  have hp2 := hp.two_le
  have hm m (h : p ^ m ∣ n + 1) : n % p ^ m + 1 = p ^ m :=
    le_antisymm (Nat.mod_lt _ (pow_pos hp.pos m)) (Nat.le_of_dvd (Nat.succ_pos _)
      ((Nat.dvd_add_right (dvd_mul_right _ (n / p ^ m))).1 (by rw [← add_assoc, Nat.div_add_mod]; exact h)))
  have hle : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hlog : a ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le (by omega) (by omega)
  calc a = ∑ j ∈ Finset.Icc 1 a, 1 := by simp
    _ ≤ ∑ j ∈ Finset.Icc 1 a, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := Finset.sum_le_sum fun j hj => by
        rw [Finset.mem_Icc] at hj
        have := hm j ((pow_dvd_pow p hj.2).trans hdvd)
        have := hp2.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
        have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
          have := Nat.mod_add_div n (p ^ j); linarith
        rw [e, Nat.add_mul_div_left _ _ (by omega)]
        have := (Nat.one_le_div_iff (by omega : 0 < p ^ j)).2 (show p ^ j ≤ 2 * (n % p ^ j) by omega)
        omega
    _ ≤ _ := Finset.sum_le_sum_of_subset fun j hj => by simp only [Finset.mem_Icc] at *; omega
