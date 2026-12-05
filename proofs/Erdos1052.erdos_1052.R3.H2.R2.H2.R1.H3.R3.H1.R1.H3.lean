import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1
import Mathlib.Tactic

theorem OMA.mod3_of_primes : ∀ d : ℕ, d ≠ 0 → (∀ p, p.Prime → p ∣ d → p % 3 = 1) → d % 3 = 1 := by
  intro d
  induction d using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intros; rfl
  | prime p hp => intro _ h; exact h p hp dvd_rfl
  | mul a b ha hb =>
    intro h0 h
    have h1 := ha (left_ne_zero_of_mul h0) (fun p hp hd => h p hp (hd.mul_right b))
    have h2 := hb (right_ne_zero_of_mul h0) (fun p hp hd => h p hp (hd.mul_left a))
    rw [Nat.mul_mod, h1, h2]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1.H3
  refine ⟨0, ?_⟩
  intro n hn _ _ _ heven hp _ hdvd
  exfalso
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hn.2 (lt_irrefl 0)
  have hodd : ¬ 2 ∣ n / 2 ^ n.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hmn : n / 2 ^ n.factorization 2 ∣ n := Nat.ordCompl_dvd n 2
  have h1 : (2 ^ n.factorization 2 + 1) % 3 = 1 := by
    refine OMA.mod3_of_primes _ (Nat.succ_ne_zero _) ?_
    intro p hpp hpd
    have hpm := hpd.trans hdvd
    have hne : p ≠ 2 := by
      rintro rfl
      exact hodd hpm
    have := hp p (Finset.mem_erase.2 ⟨hne, Nat.mem_primeFactors.2 ⟨hpp, hpm.trans hmn, hn0⟩⟩)
    omega
  obtain ⟨k, hk⟩ := heven
  have h2 : 2 ^ n.factorization 2 % 3 = 1 := by
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  omega
