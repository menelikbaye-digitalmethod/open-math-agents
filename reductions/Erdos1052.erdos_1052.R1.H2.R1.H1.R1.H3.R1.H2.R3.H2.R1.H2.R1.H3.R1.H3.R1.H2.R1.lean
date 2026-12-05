import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Reduction of step H2 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H3.R1.H3.R1` (S = {11,17,19,41,79} or {11,17,19,53,79}, a odd)

Here a = 1 (mod 6) is odd, and no simple odd prime of n is 2 mod 3.  If a prime q divides a, then
a = q * m with m odd, so 2^q + 1 divides 2^a + 1, which divides ∏_p (1 + p^(v_p n)) = 2n (unitary
perfect); hence every odd prime c of 2^q + 1 divides n.  If moreover c = 2 mod 3, c cannot be simple,
so c^2 | n and c ∈ S.  For each of the 28 primes q = 1 (mod 3), q < 1000, listed in H1/H2 we
give an explicit prime c ≥ 2100, c = 2 mod 3, dividing 2^q + 1; as every element of S is < 2100,
q ∤ a.  H1: S = {11,17,19,41,79}.  H2: S = {11,17,19,53,79}.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H3.R1.H3.R1.H2
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

private theorem dvd_n {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : c.Prime) (hc2 : c ≠ 2)
    (h : c ∣ 2 ^ padicValNat 2 n + 1) : c ∣ n := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hd : (1 + 2 ^ n.factorization 2) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2
  rw [← Nat.factorization_def n Nat.prime_two, add_comm] at h
  have := h.trans hd
  exact ((Nat.Prime.dvd_mul hc).mp this).resolve_left
    (fun h' => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h'))

private theorem inS {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcl : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (ha : padicValNat 2 n % 2 = 1) {q c : ℕ} (hc : c.Prime) (hlt : 2100 ≤ c) (h3c : c % 3 = 2)
    (hseed : c ∣ 2 ^ q + 1) (hq : q ∣ padicValNat 2 n) : c ∈ S := by
  obtain ⟨m, hm⟩ := hq
  have hmo : Odd m := by
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | h
    · exfalso
      have e : q * (j + j) = 2 * (q * j) := by ring
      rw [hm, hj, e, Nat.mul_mod_right] at ha
      exact absurd ha (by norm_num)
    · exact h
  have hdiv := hmo.nat_add_dvd_pow_add_pow (2 ^ q) 1
  simp only [one_pow, ← pow_mul] at hdiv
  have hcd : c ∣ 2 ^ padicValNat 2 n + 1 := by rw [hm]; exact hseed.trans hdiv
  have hcn := dvd_n hn hc (by omega) hcd
  have hcm : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcn, hn.2.ne'⟩
  have hf : n.factorization c ≠ 1 := fun h => hcl c hcm (by omega) h h3c
  have hpos : 0 < n.factorization c := hc.factorization_pos_of_dvd hn.2.ne' hcn
  have hf2 : 2 ≤ n.factorization c := by omega
  exact (hS c).mpr ⟨hc, by omega, (hc.pow_dvd_iff_le_factorization hn.2.ne').mpr hf2⟩

set_option maxHeartbeats 3000000 in
private theorem seeded {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcl : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (ha : padicValNat 2 n % 2 = 1) (hSs : ∀ s ∈ S, s < 2100) :
    ∀ q ∈ ({97, 193, 211, 229, 241, 331, 337, 349, 397, 421, 499, 541, 571, 577, 607, 631, 661, 727, 769, 787, 829, 853, 877, 883, 919, 937, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 97) (c := 31817) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 193) (c := 6563) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 211) (c := 4643) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 229) (c := 18754643) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 241) (c := 2411) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 331) (c := 5297) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 337) (c := 21569) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 349) (c := 131282633) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 397) (c := 13499) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 421) (c := 4211) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 499) (c := 163673) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 541) (c := 86561) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 571) (c := 9137) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 577) (c := 75011) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 607) (c := 115331) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 631) (c := 8309009) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 661) (c := 4611137) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 727) (c := 11633) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 769) (c := 77836643) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 787) (c := 942827) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 829) (c := 131147801) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 853) (c := 2465171) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 877) (c := 29819) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 883) (c := 294923) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 919) (c := 14968673) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 937) (c := 1431737) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 991) (c := 3060209) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)
  · exact fun hq => absurd (hSs _ (inS hn hS hcl ha (q := 997) (c := 614153) (by norm_num) (by decide) (by decide) (by decide +kernel) hq)) (by norm_num)

/-- Open part 1: the leaf with the 28 seeded exclusions q ∤ a, and S = {11,17,19,41,79}. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S={11,17,19,41,79} →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 25 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    13 ∣ n → 256 ∣ n.factorization 17 →
    (∀ p ∈ S, p ≠ 11 → 4 ∣ n.factorization p) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d%3=1) →
    (∀ r ∈ S, ¬ r ∣ 2^padicValNat 2 n+1) →
    (∀ q ∈ ({97, 193, 211, 229, 241, 331, 337, 349, 397, 421, 499, 541, 571, 577, 607, 631, 661, 727, 769, 787, 829, 853, 877, 883, 919, 937, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- Open part 2: the leaf with the 28 seeded exclusions q ∤ a, and S = {11,17,19,53,79}. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S={11,17,19,53,79} →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 25 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    13 ∣ n → 256 ∣ n.factorization 17 →
    (∀ p ∈ S, p ≠ 11 → 4 ∣ n.factorization p) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d%3=1) →
    (∀ r ∈ S, ¬ r ∣ 2^padicValNat 2 n+1) →
    (∀ q ∈ ({97, 193, 211, 229, 241, 331, 337, 349, 397, 421, 499, 541, 571, 577, 607, 631, 661, 727, 769, 787, 829, 853, 877, 883, 919, 937, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hSd hnot h3 ha6 ha25 hpar hsum h5 h5a h7a h11a hcl hev hd hcov h13 h256 h4 hd1 hr
  have hSs : ∀ s ∈ S, s < 2100 := by
    rcases hSd with h | h <;> (rw [h]; decide)
  have hX := seeded hn hS hcl (by omega) hSs
  rcases hSd with h | h
  · exact le_trans (hA n hn S hS h hnot h3 ha6 ha25 hpar hsum h5 h5a h7a h11a hcl hev hd hcov h13 h256 h4 hd1 hr hX) (le_max_left A B)
  · exact le_trans (hB n hn S hS h hnot h3 ha6 ha25 hpar hsum h5 h5a h7a h11a hcl hev hd hcov h13 h256 h4 hd1 hr hX) (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
