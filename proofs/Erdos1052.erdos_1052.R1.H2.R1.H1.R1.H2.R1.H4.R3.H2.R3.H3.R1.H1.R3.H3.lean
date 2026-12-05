import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3

/-!
A nontrivial prime power has only one proper unitary divisor, namely 1.
Every larger proper divisor shares the underlying prime with the quotient.
-/

open Finset

private theorem proper_unitary_divisors_prime_power {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    Erdos1052.properUnitaryDivisors (p ^ k) = {1} := by
  have power_large : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
  ext d
  simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨_, proper⟩, divisor, coprime⟩
    obtain ⟨e, ele, rfl⟩ := (Nat.dvd_prime_pow hp).mp divisor
    by_cases ez : e = 0
    · simp [ez]
    have elt : e < k := lt_of_le_of_ne ele (fun e_eq => by simp [e_eq] at proper)
    have quotient : p ^ k / p ^ e = p ^ (k - e) := by
      calc
        p ^ k / p ^ e = (p ^ e * p ^ (k - e)) / p ^ e := by
          rw [← pow_add, Nat.add_sub_of_le ele]
        _ = p ^ (k - e) := Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
    rw [quotient] at coprime
    have common := Nat.dvd_gcd (dvd_pow_self p ez)
      (dvd_pow_self p (by omega : k - e ≠ 0))
    change Nat.gcd _ _ = 1 at coprime
    rw [coprime] at common
    exact (hp.ne_one (Nat.dvd_one.mp common)).elim
  · rintro rfl
    exact ⟨⟨le_rfl, power_large⟩, one_dvd _, Nat.coprime_one_left _⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3.H3 := by
  rintro n ⟨hsum, _⟩ p k hp rfl
  by_cases hk : k = 0
  · subst k
    norm_num [Erdos1052.properUnitaryDivisors] at hsum
  have power_large : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
  rw [proper_unitary_divisors_prime_power hp hk, sum_singleton] at hsum
  omega
