import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1.R1.H2
-- Credit: @survexman

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1_H2_R1

-- Here e_Q = v_Q(n) is 12 mod 16, so e_Q / 4 is odd. For every odd d dividing e_Q,
-- Q^(4d) + 1 divides Q^e_Q + 1, which divides 2n by the balance equation. Hence every odd
-- prime factor of Q^(4d) + 1 divides n. For d = 3 the prime 937 < 2100 appears, which is not
-- in the allowed list of small primes: so 3 does not divide e_Q. The same argument with
-- 41, 281, 137, 929, 521, 569, 1753, 1553, 857, 1193 excludes d = 5, 7, 17, 29, 65, 71, 73, 97, 107, 149.
-- The two children are the remaining classes e_Q = 1, 2 mod 3 with these exclusions recorded.
-- To stay under the statement length limit, hypotheses implied by the retained ones are dropped
-- (v_2(n) = 512 mod 1024 implies 4 | v_2(n), 16 | v_2(n), v_2(n) != 32 mod 64, 48 <= v_2(n);
-- e_Q = 12 mod 16 implies the other residue conditions on e_Q and Q^e_Q = 4 mod 17; 6 <= |S|).

lemma small_prime_dvd {n q p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hqn : q ∣ n)
    (hp2 : p % 2 = 1) (hd2 : d % 2 = 1) (hpd : p ∣ q ^ (4 * d) + 1)
    (he : n.factorization q % 16 = 12) (hd : d ∣ n.factorization q) : p ∣ n := by
  obtain ⟨k, hk⟩ : ∃ k, n.factorization q = 4 * k := ⟨n.factorization q / 4, by omega⟩
  have hkodd : k % 2 = 1 := by omega
  have hcop : Nat.Coprime d 4 := by
    have h2 : Nat.Coprime d 2 := (Nat.odd_iff.mpr hd2).coprime_two_right
    exact Nat.Coprime.pow_right 2 h2
  have hdk : d ∣ k := by
    rw [hk] at hd
    exact hcop.dvd_of_dvd_mul_left hd
  obtain ⟨j, hj⟩ := hdk
  have hjodd : Odd j := by
    have hko : Odd k := Nat.odd_iff.mpr hkodd
    rw [hj] at hko
    exact (Nat.odd_mul.mp hko).2
  have h1 : q ^ (4 * d) + 1 ∣ (q ^ (4 * d)) ^ j + 1 ^ j := hjodd.nat_add_dvd_pow_add_pow _ _
  have h2 : (q ^ (4 * d)) ^ j + 1 ^ j = 1 + q ^ n.factorization q := by
    rw [hk, hj, one_pow, ← pow_mul, add_comm, mul_assoc]
  rw [h2] at h1
  have h3 : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun s => 1 + s ^ n.factorization s)
      (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩)
  have h4 : p ∣ 2 * n := (hpd.trans h1).trans h3
  exact ((Nat.odd_iff.mpr hp2).coprime_two_right).dvd_of_dvd_mul_left h4

lemma kill {n q p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hqn : q ∣ n)
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (he : n.factorization q % 16 = 12) (hp : p.Prime) (hlt : p < 2100) (hp2 : p % 2 = 1)
    (hd2 : d % 2 = 1)
    (hne : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 19 ∧ p ≠ 31 ∧ p ≠ 223 ∧ p ≠ 607)
    (hpd : p ∣ q ^ (4 * d) + 1) : ¬ d ∣ n.factorization q := by
  intro hd
  have hpn : p ∣ n := small_prime_dvd hn hq hqn hp2 hd2 hpd he hd
  have hlist := hsmall p hp hpn hlt
  omega

lemma mod_three_cases {e : ℕ} (h : ¬ 3 ∣ e) : e % 3 = 1 ∨ e % 3 = 2 := by omega

def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
  3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
  31 ∣ n →
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
  223 ∣ n → 607 ∣ n →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
  S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  padicValNat 2 n % 1024 = 512 →
  2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
      1 + (padicValNat 2 n).factorization p = n.factorization p) →
  M^64∣n → 64∣n.factorization M → Q^4∣n →
  6 ≤ S.card →
  (1117553^4∣n ∧ 4∣n.factorization 1117553 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 1117553) = n.factorization 1117553) →
  (2091409^16∣n ∧ 16∣n.factorization 2091409 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 2091409) = n.factorization 2091409) →
n.factorization Q % 16 = 12 →
  n.factorization Q % 3 = 1 →
  (∀ d ∈ ({5,7,17,29,65,71,73,97,107,149} : Finset ℕ), ¬ d ∣ n.factorization Q) →
  padicValNat 2 n ≤ A

def H2 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
  3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
  31 ∣ n →
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
  223 ∣ n → 607 ∣ n →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
  S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  padicValNat 2 n % 1024 = 512 →
  2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
      1 + (padicValNat 2 n).factorization p = n.factorization p) →
  M^64∣n → 64∣n.factorization M → Q^4∣n →
  6 ≤ S.card →
  (1117553^4∣n ∧ 4∣n.factorization 1117553 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 1117553) = n.factorization 1117553) →
  (2091409^16∣n ∧ 16∣n.factorization 2091409 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 2091409) = n.factorization 2091409) →
n.factorization Q % 16 = 12 →
  n.factorization Q % 3 = 2 →
  (∀ d ∈ ({5,7,17,29,65,71,73,97,107,149} : Finset ℕ), ¬ d ∣ n.factorization Q) →
  padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall h223 h607 h48 hgain hlo hhi h2626 hex h1024 h2424 hne8
  intro M
  intro Q
  intro hledger hM64 hvM hQ4 hvQ hne16 hne64q hne256 hsc4 he8 hsc6 h1117 h2091 hres hpow
  have hQeq : Q = 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := rfl
  have hQS : Q ∈ S := (hledger Q (by simp)).1
  have hQp : Q.Prime := ((hS Q).mp hQS).1
  have hQn : Q ∣ n := (dvd_pow_self Q (by norm_num)).trans hQ4
  have hexcl : ∀ d ∈ ({5,7,17,29,65,71,73,97,107,149} : Finset ℕ), ¬ d ∣ n.factorization Q := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill hn hQp hQn hsmall hres (p := 41) (d := 5) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 41 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 5) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 281) (d := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 281 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 7) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 137) (d := 17) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 137 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 17) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 929) (d := 29) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 929 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 29) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 521) (d := 65) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 521 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 65) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 569) (d := 71) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 569 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 71) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 1753) (d := 73) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 1753 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 73) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 1553) (d := 97) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 1553 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 97) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 857) (d := 107) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 857 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 107) + 1)
    · exact kill hn hQp hQn hsmall hres (p := 1193) (d := 149) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 1193 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 149) + 1)
  have h3e : ¬ 3 ∣ n.factorization Q :=
    kill hn hQp hQn hsmall hres (p := 937) (d := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel : 937 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (4 * 3) + 1)
  have hcases : n.factorization Q % 3 = 1 ∨ n.factorization Q % 3 = 2 := mod_three_cases h3e
  rcases hcases with hr | hr
  · exact (hA1 n hn hsq S hS hlarge hprod h3 h5 h7 h19 hN h31 hsmall h223 h607 hgain hhi h2626 hex h1024 h2424 hne8 hledger hM64 hvM hQ4 hsc6 h1117 h2091 hres hr hexcl).trans (Nat.le_max_left _ _)
  · exact (hA2 n hn hsq S hS hlarge hprod h3 h5 h7 h19 hN h31 hsmall h223 h607 hgain hhi h2626 hex h1024 h2424 hne8 hledger hM64 hvM hQ4 hsc6 h1117 h2091 hres hr hexcl).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1_H2_R1
