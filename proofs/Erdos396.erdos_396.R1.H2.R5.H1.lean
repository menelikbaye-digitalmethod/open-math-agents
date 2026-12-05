import OMAReductions.R_Erdos396_erdos_396_R1_H2_R5
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R5.H1 := by
  refine ⟨fun p n hp => ?_, fun p a n hp hd => ?_⟩
  · have := Fact.mk hp
    have hfac : (2 * n).factorial = n.centralBinom * n.factorial * n.factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
      rw [show 2 * n - n = n by omega] at h; exact h.symm
    have hv : padicValNat p (2 * n).factorial =
        padicValNat p n.centralBinom + 2 * padicValNat p n.factorial := by
      rw [hfac, padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero n), padicValNat.mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)]
      omega
    have l1 := sub_one_mul_padicValNat_factorial (p := p) n
    have l2 := sub_one_mul_padicValNat_factorial (p := p) (2 * n)
    have hmul : (p - 1) * padicValNat p (2 * n).factorial =
        (p - 1) * padicValNat p n.centralBinom + 2 * ((p - 1) * padicValNat p n.factorial) := by
      rw [hv]; ring
    have d1 := Nat.digit_sum_le p n
    have d2 := Nat.digit_sum_le p (2 * n)
    rw [Nat.factorization_def _ hp]; omega
  · have := Fact.mk hp
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
      padicValNat_choose' (b := a + Nat.log p (n + n) + 1) (by omega)]
    calc a = (Finset.Ico 1 (a + 1)).card := by simp
      _ ≤ _ := Finset.card_le_card fun j hj => by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
        obtain ⟨t, ht⟩ := (pow_dvd_pow p (show j ≤ a by omega)).trans hd
        have hpj : 2 ≤ p ^ j := hp.two_le.trans (le_self_pow₀ hp.one_lt.le (by omega))
        have hmod : n % p ^ j = p ^ j - 1 := by
          have ht1 : 1 ≤ t := by rcases t with _ | t <;> omega
          have hle : p ^ j ≤ p ^ j * t := Nat.le_mul_of_pos_right _ ht1
          have : n = (p ^ j - 1) + p ^ j * (t - 1) := by rw [Nat.mul_sub_one]; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
