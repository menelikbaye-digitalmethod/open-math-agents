import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1
import Mathlib

namespace Go2

theorem key (p : ℕ) (hp : p.Prime) : ∀ q : ℕ, (∀ d ∈ p.digits q, 2 * d < p) →
    ¬ p ∣ Nat.centralBinom q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hd hdvd
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [Nat.centralBinom_zero] at hdvd
      exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
    have hdig := Nat.digits_def' hp.one_lt hq
    rw [hdig] at hd
    have h0 : 2 * (q % p) < p := hd _ List.mem_cons_self
    have hrest : ∀ d ∈ p.digits (q / p), 2 * d < p :=
      fun d hd' => hd d (List.mem_cons_of_mem _ hd')
    have ih' := ih (q / p) (Nat.div_lt_self hq hp.one_lt) hrest
    have hsplit : 2 * q = 2 * (q % p) + p * (2 * (q / p)) := by
      have := Nat.mod_add_div q p
      nlinarith
    have hmod : (2 * q) % p = 2 * (q % p) := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (2 * q) / p = 2 * (q / p) := by
      rw [hsplit, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h0, zero_add]
    have : Fact p.Prime := ⟨hp⟩
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * q) (k := q) (p := p)
    rw [hmod, hdiv] at hlucas
    rw [Nat.centralBinom_eq_two_mul_choose] at hdvd
    have hprod : p ∣ (2 * (q % p)).choose (q % p) * (2 * (q / p)).choose (q / p) :=
      (Nat.ModEq.dvd_iff hlucas (dvd_refl p)).mp hdvd
    rcases hp.dvd_mul.mp hprod with h | h
    · have hfac : (2 * (q % p)).choose (q % p) ∣ (2 * (q % p)).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (q % p)) (k := q % p) (by omega)
        rw [mul_assoc] at this
        exact Dvd.intro _ this
      have := hp.dvd_factorial.mp (h.trans hfac)
      omega
    · rw [← Nat.centralBinom_eq_two_mul_choose] at h
      exact ih' h

end Go2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1.H2 := by
  intro p q hp hd
  exact Go2.key p hp q hd
