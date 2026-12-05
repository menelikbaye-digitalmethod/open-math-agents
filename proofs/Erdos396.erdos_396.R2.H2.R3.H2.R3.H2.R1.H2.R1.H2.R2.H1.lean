import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R2
-- Credit: @futurum-dev
-- Shortening: @AlfredMelson. Derive the universal inequality equivalence by negating
-- the existing existential carry equivalence, avoiding two repeated contradiction proofs.

/-! A carry position exists iff some base-p digit d has p <= 2 d (via n mod p^(j+1) = n mod p^j + p^j d_j).
The digits of p q + i are i (small, since 2 i < p) followed by the digits of q. -/

theorem carry_iff_digit_aux (p q : ℕ) (hp : 1 < p) :
    (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)) ↔ ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p) := by
  constructor
  · rintro ⟨j, hj1, hj⟩
    induction j with
    | zero => omega
    | succ j ih =>
      have hpos : 0 < p ^ j := Nat.pow_pos (by omega)
      rw [Nat.mod_pow_succ, pow_succ] at hj
      by_cases h : 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)
      · exact ih h.1 h.2
      · refine ⟨j, ?_⟩
        have hlt : 2 * (q % p ^ j) < p ^ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp [Nat.mod_one]
          · by_contra hc
            exact h ⟨hj0, by omega⟩
        by_contra hd
        have hd' : 2 * (q / p ^ j % p) + 1 ≤ p := by omega
        have h3 := Nat.mul_le_mul_left (p ^ j) hd'
        nlinarith
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    have h3 := Nat.mul_le_mul_left (p ^ r) hr
    nlinarith [Nat.zero_le (q % p ^ r)]

theorem digits_small_aux (p : ℕ) (hp : 2 ≤ p) (q : ℕ) :
    (∀ r : ℕ, 2 * ((q / p ^ r) % p) < p) ↔ ∀ d ∈ Nat.digits p q, 2 * d < p := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
      omega
    · rw [Nat.digits_def' (by omega) hq]
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [← ih (q / p) (Nat.div_lt_self hq (by omega))]
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun r => ?_⟩
        have h1 := h (r + 1)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at h1
      · rintro ⟨h0, h⟩ r
        cases r with
        | zero => simpa using h0
        | succ r =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          exact h r

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro p q i hp hi
  rw [← digits_small_aux p hp q]
  have hn := not_congr (carry_iff_digit_aux p (p * q + i) (by omega))
  simp only [not_exists, not_and, not_le] at hn
  rw [hn]
  have hdiv : (p * q + i) / p = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  constructor
  · intro h r
    have h1 := h (r + 1)
    rwa [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] at h1
  · intro h r
    cases r with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact hi
    | succ r =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact h r
