import OMAReductions.R_oeis_a098375_R1
import Mathlib

namespace BernNSF

open Finset

/-- The finite set of primes in von Staudt-Clausen for `B_{2k}`. -/
abbrev vsPrimes (k : ℕ) : Finset ℕ :=
  (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)

/-- `(1/q) * ∏ s = ∏ (s.erase q)` for `q ∈ s` nonzero. -/
lemma inv_mul_prod_erase (s : Finset ℕ) (q : ℕ) (hq : q ∈ s) (h0 : q ≠ 0) :
    (1 / (q : ℚ)) * ∏ r ∈ s, (r : ℚ) = ∏ r ∈ s.erase q, (r : ℚ) := by
  rw [← Finset.mul_prod_erase s (fun r => (r : ℚ)) hq]
  have : (q : ℚ) ≠ 0 := by exact_mod_cast h0
  field_simp

/-- The denominator of `B_{2k}` divides the product of the von Staudt-Clausen primes. -/
lemma den_dvd_prod (k : ℕ) : (bernoulli (2 * k)).den ∣ ∏ r ∈ vsPrimes k, r := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := vsPrimes k with hs
  set P : ℕ := ∏ r ∈ s, r with hP
  have hP0 : (P : ℚ) ≠ 0 := by
    rw [hP]; push_cast
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have : r.Prime := (Finset.mem_filter.mp hr).2.1
    exact_mod_cast this.ne_zero
  set z : ℤ := I * P - ∑ q ∈ s, ∏ r ∈ s.erase q, (r : ℤ) with hz
  have hx : bernoulli (2 * k) = (z : ℚ) / P := by
    rw [eq_div_iff hP0]
    have hsum : (∑ q ∈ s, (1 : ℚ) / q) * P = ∑ q ∈ s, ∏ r ∈ s.erase q, (r : ℚ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      rw [hP]; push_cast
      exact inv_mul_prod_erase s q hq hqp.ne_zero
    have hb : bernoulli (2 * k) = (I : ℚ) - ∑ q ∈ s, (1 : ℚ) / q := by
      rw [hI]; ring
    rw [hb, sub_mul, hsum, hz]
    push_cast
    ring
  have h := Rat.den_dvd z (P : ℤ)
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  rw [← hx] at h
  exact_mod_cast h

/-- A prime `p` does not have `p * p` dividing a product of distinct primes. -/
lemma not_sq_dvd_prod_primes (s : Finset ℕ) (hs : ∀ r ∈ s, r.Prime) (p : ℕ) (hp : p.Prime) :
    ¬ p * p ∣ ∏ r ∈ s, r := by
  intro h
  have hp1 : p ∣ ∏ r ∈ s, r := (Dvd.intro p rfl).trans h
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp1
  have hpa' : p = a := (Nat.prime_dvd_prime_iff_eq hp (hs a ha)).mp hpa
  subst hpa'
  rw [← Finset.mul_prod_erase s (fun r => r) ha] at h
  have h2 : p ∣ ∏ r ∈ s.erase p, r := Nat.dvd_of_mul_dvd_mul_left hp.pos h
  obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h2
  have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hs b (Finset.mem_of_mem_erase hb))).mp hpb
  exact (Finset.ne_of_mem_erase hb) this.symm

/-- `p * p ∤ den B_{2k}` for every prime `p`. -/
lemma not_sq_dvd_den (k p : ℕ) (hp : p.Prime) : ¬ p * p ∣ (bernoulli (2 * k)).den := fun h =>
  not_sq_dvd_prod_primes (vsPrimes k) (fun _ hr => (Finset.mem_filter.mp hr).2.1) p hp
    (h.trans (den_dvd_prod k))

end BernNSF

theorem OMA.solution : OMA.R_oeis_a098375_R1.H1 := by
  intro n hn hodd hsq ⟨z, hz⟩
  obtain ⟨k, hk⟩ := hodd
  subst hk
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  rw [show 2 * k + 1 - 1 = 2 * k by omega] at hz
  set x : ℚ := bernoulli (2 * k) with hx
  have hxd : x * (x.den : ℚ) = x.num := Rat.mul_den_eq_num x
  set m : ℕ := 2 * k + 1 with hm
  have hD0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hQ : (m : ℚ) * ((m : ℚ) ^ (2 * k) - 1) * x.num - x.den = m * (z * x.den) := by
    rw [← hxd]
    linear_combination (x.den : ℚ) * hz
  have hZ : (m : ℤ) * ((m : ℤ) ^ (2 * k) - 1) * x.num - x.den = m * (z * x.den) := by
    exact_mod_cast hQ
  have hdvd : (m : ℤ) ∣ (x.den : ℤ) :=
    ⟨((m : ℤ) ^ (2 * k) - 1) * x.num - z * x.den, by linear_combination -1 * hZ⟩
  have hdvd' : m ∣ x.den := by exact_mod_cast hdvd
  exact BernNSF.not_sq_dvd_den k p hp (hpp.trans hdvd')
