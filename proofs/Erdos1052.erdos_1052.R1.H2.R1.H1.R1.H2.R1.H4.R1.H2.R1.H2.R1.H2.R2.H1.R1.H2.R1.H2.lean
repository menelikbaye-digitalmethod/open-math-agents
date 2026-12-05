import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1
-- Credit: @muhuuh

/-!
The 2-adic count. With 11 the only repeated odd prime, the unitary balance reads
  (2^a + 1) (1 + 11^e) prod_{p in P} (p + 1) = 2^(a+1) 11^e prod_{p in P} p,
where P is the set of odd simple primes. Every p + 1 and 1 + 11^e is even, so 2^(|P|+1) divides
the left side, while the right side is 2^(a+1) times an odd number. Hence |P| <= a, and the simple
primes above 11 form a subset of P.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem erdos1052_w9_two_adic_card {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 11 ^ e * ∏ p ∈ P, p) :
    P.card ≤ a := by
  have h1 : 2 ^ P.card ∣ ∏ p ∈ P, (p + 1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    have hodd : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
    exact even_iff_two_dvd.mp (Odd.add_odd hodd odd_one)
  have h2 : 2 ∣ 1 + 11 ^ e :=
    even_iff_two_dvd.mp (Odd.add_odd odd_one (Odd.pow (by decide)))
  have h3 : 2 ^ (P.card + 1) ∣ (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [pow_succ, mul_assoc, mul_comm (2 ^ P.card) 2]
    exact Dvd.dvd.mul_left (mul_dvd_mul h2 h1) _
  rw [E, mul_assoc] at h3
  have hcop : Nat.Coprime (2 ^ (P.card + 1)) (11 ^ e * ∏ p ∈ P, p) := by
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow _ _ (by norm_num)
    · apply Nat.Coprime.prod_right
      intro p hp
      exact Nat.Coprime.pow_left _
        ((Nat.coprime_primes Nat.prime_two (hP p hp).1).mpr (hP p hp).2.symm)
  have h4 : 2 ^ (P.card + 1) ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right h3
  have h5 : P.card + 1 ≤ a + 1 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro n hn hu
  obtain ⟨h11n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11f (by norm_num) hsimp
  have hcard := erdos1052_w9_two_adic_card hP E
  have hsub : (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1) ⊆
      (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)) := by
    intro q hq
    obtain ⟨hqn, hlt, _⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hqn⟩, ?_⟩
    rw [Finset.mem_singleton]
    omega
  rw [← Nat.factorization_def n Nat.prime_two]
  exact (Finset.card_le_card hsub).trans hcard
