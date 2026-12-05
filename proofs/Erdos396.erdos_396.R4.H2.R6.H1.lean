import OMAReductions.R_Erdos396_erdos_396_R4_H2_R6
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R6.H1 := fun p q i hp hi => by
  have := Fact.mk hp
  have key : ∀ m, (p - 1) * (Nat.centralBinom m).factorization p + (p.digits (2 * m)).sum = 2 * (p.digits m).sum := fun m => by
    have hfac : (2 * m).factorial = m.centralBinom * m.factorial * m.factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
      rw [show 2 * m - m = m by omega] at h; exact h.symm
    have hv : padicValNat p (2 * m).factorial = padicValNat p m.centralBinom + 2 * padicValNat p m.factorial := by
      rw [hfac, padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero m) (Nat.factorial_ne_zero m))
        (Nat.factorial_ne_zero m), padicValNat.mul (Nat.centralBinom_ne_zero m) (Nat.factorial_ne_zero m)]; omega
    have l1 := sub_one_mul_padicValNat_factorial (p := p) m
    have l2 := sub_one_mul_padicValNat_factorial (p := p) (2 * m)
    have hmul : (p - 1) * padicValNat p (2 * m).factorial =
        (p - 1) * padicValNat p m.centralBinom + 2 * ((p - 1) * padicValNat p m.factorial) := by rw [hv]; ring
    have d1 := Nat.digit_sum_le p m; have d2 := Nat.digit_sum_le p (2 * m)
    rw [Nat.factorization_def _ hp]; omega
  have dadd : ∀ r a, r < p → (p.digits (p * a + r)).sum = r + (p.digits a).sum := fun r a hr => by
    by_cases h : r = 0 ∧ a = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [add_comm, Nat.digits_add p hp.one_lt r a hr (not_and_or.mp h), List.sum_cons]
  have h1 := key (p * q + i); have h2 := key q
  rw [show 2 * (p * q + i) = p * (2 * q) + 2 * i by ring, dadd (2 * i) (2 * q) hi, dadd i q (by omega)] at h1
  exact Nat.eq_of_mul_eq_mul_left (show 0 < p - 1 by have := hp.two_le; omega) (by omega)
