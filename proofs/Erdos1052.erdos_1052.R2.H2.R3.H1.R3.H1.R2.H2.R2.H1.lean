import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2.H1 := by
  classical
  intro c a S hc ha b u hS balance
  have odd := Nat.odd_iff.mp hc
  have c0 : c ≠ 0 := by omega
  have c2 : ¬ 2 ∣ c := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have a0 : a ≠ 0 := by omega
  have p0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have b0 : b ≠ 0 := mul_ne_zero p0 c0
  have p2 : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self 2 a0
  have hb2 : 2 ∣ b := p2.mul_right c
  have no2 : 2 ∉ c.primeFactors := fun h => c2 (Nat.dvd_of_mem_primeFactors h)
  have primes : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul p0 c0, Nat.primeFactors_prime_pow a0 Nat.prime_two, Finset.singleton_union]
  have at_two : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul p0 c0, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd c2, add_zero]
  have at_odd (q : ℕ) (hq : q ∈ c.primeFactors) : b.factorization q = c.factorization q := by
    have qp := Nat.prime_of_mem_primeFactors hq
    have qt : ¬ q ∣ (2 : ℕ) ^ a := by
      intro h
      have hq2 := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h)
      exact no2 (hq2 ▸ hq)
    dsimp only [b]
    rw [Nat.factorization_mul p0 c0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd qt, zero_add]
  let v := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have split : u = (1 + 2 ^ a) * v := by
    dsimp only [u, v]
    rw [primes, Finset.prod_insert no2, at_two]
    exact congrArg (fun x : ℕ => (1 + 2 ^ a) * x)
      (Finset.prod_congr rfl fun q hq => by rw [at_odd q hq])
  have shiftOdd : ¬ 2 ∣ (1 + (2 : ℕ) ^ a) := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd p2
    have h1 := Nat.mod_eq_zero_of_dvd h
    omega
  have v0 : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have shift0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have prod0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hprod : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (g := fun p : ℕ => p) (fun p hp => (hS p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp d
    exact (hS p hp).2 (e ▸ hb2)
  have left : (u * (∏ p ∈ S, (1 + p))).factorization 2 =
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ p ∈ S, (1 + p).factorization 2) := by
    rw [split, Nat.factorization_mul (mul_ne_zero (by positivity) v0) shift0, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) v0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd shiftOdd, zero_add]
    dsimp only [v]
    rw [Nat.factorization_prod_apply (fun _ _ => by positivity : ∀ q ∈ c.primeFactors, 1 + q ^ c.factorization q ≠ 0),
      Nat.factorization_prod_apply (fun _ _ => by positivity : ∀ p ∈ S, 1 + p ≠ 0)]
  have right : (2 * b * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by decide) b0) prod0, Finsupp.add_apply, hprod, add_zero,
      Nat.factorization_mul (by decide) b0, Finsupp.add_apply, Nat.prime_two.factorization_self, at_two, Nat.add_comm]
  exact right.symm.trans ((congrArg (fun n : ℕ => n.factorization 2) balance).symm.trans left)
