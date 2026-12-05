import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H1: if an odd prime q divides a and 2^a + 1 then q^2 divides 2^a + 1 (lifting the exponent),
-- and 2^a + 1 divides 2 n (prod_eq_two_mul of reduction Erdos1052.erdos_1052.R1), so q^2 divides n and q = 5.

namespace OMA.P_Erdos1052_wieferich

lemma sq_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqa : q ∣ a) (hqd : q ∣ 2 ^ a + 1) :
    q ^ 2 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := hqa
  have : Fact q.Prime := ⟨hq⟩
  have e1 : (2 : ZMod q) ^ (q * m) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ (q * m) + 1) q).2 hqd
    push_cast at h
    linear_combination h
  have e2 : (2 : ZMod q) ^ m = -1 := by
    rw [mul_comm, pow_mul, ZMod.pow_card] at e1
    exact e1
  have hm : q ∣ 2 ^ m + 1 := by
    apply (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).1
    push_cast
    linear_combination e2
  have hmz : (q : ℤ) ∣ (2 : ℤ) ^ m - (-1) := by
    have : (q : ℤ) ∣ ((2 ^ m + 1 : ℕ) : ℤ) := by exact_mod_cast hm
    simpa using this
  have hk := dvd_sub_pow_of_dvd_sub hmz 1
  have hodd : Odd q := hq.odd_of_ne_two hq2
  rw [pow_one, hodd.neg_one_pow, ← pow_mul, mul_comm m q] at hk
  have hk' : ((q ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (q * m) + 1 : ℕ) : ℤ) := by
    push_cast
    simpa using hk
  exact_mod_cast hk'

end OMA.P_Erdos1052_wieferich

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro n hn huniq q hq hq2 hqa hqd
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha : padicValNat 2 n ≠ 0 := by
    intro h0
    rw [h0] at hqd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (by simpa using hqd))
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hdvd
  have hsq := (OMA.P_Erdos1052_wieferich.sq_dvd hq hq2 hqa hqd).trans hdvd
  have hcop : Nat.Coprime (q ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact (huniq q).1 ⟨hq, hq2, hcop.dvd_of_dvd_mul_left hsq⟩
