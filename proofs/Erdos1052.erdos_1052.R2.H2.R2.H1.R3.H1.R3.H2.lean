import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R3.H2

Let `t ∈ S` with `c + 1 < t`. Since `t` divides `∏ S` it divides the right side of the balance
equation, hence the left side `u * ∏ (1 + p)`. If `t` divides `∏ (1 + p)`, primality gives `t ∣ 1 + y`
for some `y ∈ S`. Otherwise `t ∣ 1 + q ^ v` for a prime `q ∣ b` with `v = b.factorization q`.
For `q = 2` we get `v = a` because `c` is odd, so `t ∣ 2 ^ a + 1`. For odd `q` the prime power
`q ^ v` divides `b = 2 ^ a * c` and is coprime to `2 ^ a`, so it divides `c`; then
`t ≤ 1 + q ^ v ≤ c + 1 < t`, a contradiction.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3.H2 := by
  intro c hc a S b u _ha _hsub hS hbal t ht hct
  have htp : t.Prime := (hS t ht).1
  have hc0 : c ≠ 0 := (Nat.pos_of_ne_zero (by rintro rfl; exact (Nat.not_odd_zero hc))).ne'
  -- t divides the right side, hence the left side
  have htR : t ∣ u * ∏ p ∈ S, (1 + p) := by
    rw [hbal]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p : ℕ => p) ht) _
  rcases htp.prime.dvd_or_dvd htR with htu | htS
  · -- t divides some factor 1 + q ^ v of u
    obtain ⟨q, hq, htq⟩ := (htp.prime.dvd_finsetProd_iff
      (fun q : ℕ => 1 + q ^ b.factorization q)).mp htu
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    by_cases hq2 : q = 2
    · subst hq2
      left
      have h2c : ¬ 2 ∣ c := by
        rintro ⟨k, hk⟩
        obtain ⟨m, hm⟩ := hc
        omega
      have hv : b.factorization 2 = a := by
        show (2 ^ a * c).factorization 2 = a
        rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
      rw [hv] at htq
      simpa [add_comm] using htq
    · exfalso
      have hcop : Nat.Coprime (q ^ b.factorization q) (2 ^ a) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2)
      have hqb : q ^ b.factorization q ∣ 2 ^ a * c := Nat.ordProj_dvd b q
      have hqc : q ^ b.factorization q ∣ c := hcop.dvd_of_dvd_mul_left hqb
      have hle : q ^ b.factorization q ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hqc
      have hle2 : t ≤ 1 + q ^ b.factorization q := Nat.le_of_dvd (by omega) htq
      omega
  · right
    exact (htp.prime.dvd_finsetProd_iff (fun p : ℕ => 1 + p)).mp htS
