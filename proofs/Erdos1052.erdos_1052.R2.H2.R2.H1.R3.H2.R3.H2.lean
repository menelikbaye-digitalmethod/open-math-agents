import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R3.H2
-- With b = 2^a c (c odd), u the product of 1 + q^(v_q b) over the prime factors q of b, and the balance
-- u * prod_S (1 + p) = 2b * prod_S p over a set S of primes: every t in S with c + 1 < t divides 2^a + 1 or
-- divides 1 + y for some y in S. Proof: t divides the right side, hence u or prod_S (1 + p). A factor
-- 1 + q^(v_q b) with q odd is at most c + 1 < t, so q = 2, and v_2(b) = a.

namespace OMA.P_Erdos1052_SupportOfDvd

/-- For `b = 2 ^ a * c` with `c` odd, an odd prime `q` has `q ^ (b.factorization q) ≤ c`. -/
lemma pow_factorization_le_of_odd {a c q : ℕ} (hc : Odd c) (hq : q.Prime) (hq2 : q ≠ 2) :
    q ^ (2 ^ a * c).factorization q ≤ c := by
  have hdvd : q ^ (2 ^ a * c).factorization q ∣ 2 ^ a * c := Nat.ordProj_dvd _ q
  have hcop : Nat.Coprime (q ^ (2 ^ a * c).factorization q) (2 ^ a) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
  exact Nat.le_of_dvd hc.pos (hcop.dvd_of_dvd_mul_left hdvd)

/-- For `c` odd, the exponent of `2` in `2 ^ a * c` is `a`. -/
lemma factorization_two_of_odd {a c : ℕ} (hc : Odd c) : (2 ^ a * c).factorization 2 = a := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by
    rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hc
  rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul,
    mul_one, Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]

end OMA.P_Erdos1052_SupportOfDvd

open OMA.P_Erdos1052_SupportOfDvd in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3.H2 := by
  intro c hc a S b u _ha _hsub hS hbal t ht hct
  have htp : t.Prime := (hS t ht).1
  have ht_rhs : t ∣ (2 * b) * ∏ p ∈ S, p :=
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p : ℕ => p) ht) _
  rw [← hbal] at ht_rhs
  rcases htp.dvd_mul.mp ht_rhs with htu | htS
  · obtain ⟨q, hq, htq⟩ := (htp.prime.dvd_finsetProd_iff _).mp htu
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    by_cases hq2 : q = 2
    · subst hq2
      left
      have hfac : b.factorization 2 = a := factorization_two_of_odd hc
      rw [hfac, add_comm] at htq
      exact htq
    · exfalso
      have hle : q ^ b.factorization q ≤ c := pow_factorization_le_of_odd hc hqp hq2
      have htle : t ≤ 1 + q ^ b.factorization q := Nat.le_of_dvd (by positivity) htq
      omega
  · right
    obtain ⟨y, hy, hty⟩ := (htp.prime.dvd_finsetProd_iff _).mp htS
    exact ⟨y, hy, hty⟩
