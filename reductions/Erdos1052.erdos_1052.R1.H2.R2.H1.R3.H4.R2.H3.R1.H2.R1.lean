import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R2.H3.R1.H2
-- Credit: @ivanstambuk

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1_H2_R1

open Finset

-- Split by the 2-adic valuation of e, the (even) exponent of 3 in n. Since 1 + 3^e divides 2n,
-- the class e = 2^v mod 2^(v+1) puts every odd prime factor of 3^(2^v) + 1 into n:
-- 3^2 + 1 = 2 * 5, 3^4 + 1 = 2 * 41, 3^8 + 1 = 2 * 17 * 193.

private theorem pow_shift_dvd (x v m : ℕ) (hm : Odd m) :
    x ^ (2 ^ v) + 1 ∣ x ^ (2 ^ v * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (x ^ (2 ^ v)) 1 hm
  rw [one_pow, ← pow_mul] at h
  exact h

/-- If the exponent e of the prime p in a unitary perfect n is 2^v modulo 2^(v+1), then every odd
prime factor of p^(2^v) + 1 divides n. -/
private theorem forced_dvd {n p r v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hpn : p ∣ n) (hmod : n.factorization p % (2 * 2 ^ v) = 2 ^ v) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ p ^ (2 ^ v) + 1) : r ∣ n := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  set e := n.factorization p with he
  have hsplit : 2 ^ v * (2 * (e / (2 * 2 ^ v)) + 1) = e := by
    have h := Nat.div_add_mod e (2 * 2 ^ v)
    rw [hmod] at h
    calc 2 ^ v * (2 * (e / (2 * 2 ^ v)) + 1) = 2 * 2 ^ v * (e / (2 * 2 ^ v)) + 2 ^ v := by ring
      _ = e := h
  have h1 : p ^ (2 ^ v) + 1 ∣ 1 + p ^ e := by
    have h := pow_shift_dvd p v _ (odd_two_mul_add_one (e / (2 * 2 ^ v)))
    rw [hsplit] at h
    rw [add_comm 1]
    exact h
  have h2 : 1 + p ^ e ∣ 2 * n := by
    rw [← hbal]
    exact dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf
  exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left
    (hrd.trans (h1.trans h2))

/-- The exponent of 3 is 2 modulo 4, which forces the prime 5. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    n.factorization 3 % 4 = 2 → 5 ∣ n →
    padicValNat 2 n ≤ A

/-- The exponent of 3 is 4 modulo 8, which forces the prime 41. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    n.factorization 3 % 8 = 4 → 41 ∣ n →
    padicValNat 2 n ≤ A

/-- The exponent of 3 is 8 modulo 16, which forces the primes 17 and 193. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    n.factorization 3 % 16 = 8 → 17 ∣ n → 193 ∣ n →
    padicValNat 2 n ≤ A

/-- The exponent of 3 is divisible by 16. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    16 ∣ n.factorization 3 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hsq hodd h5 h3d h9 hEven hTwo hRes hProd hSub hCard hLow hLow2 hUp hSimple
  have h3n : 3 ∣ n := (by norm_num : 3 ∣ 9).trans h9
  have hpar : n.factorization 3 % 2 = 0 := Nat.even_iff.mp hEven
  by_cases c1 : n.factorization 3 % 4 = 2
  · have hf : 5 ∣ n := forced_dvd (v := 1) (r := 5) hn Nat.prime_three h3n c1
      (by norm_num) (by norm_num) (by decide)
    exact (h1 n hn hsq hodd h5 h3d h9 hEven hTwo hRes hProd hSub hCard hLow hLow2 hUp hSimple c1 hf).trans
      ((le_max_left A1 A2).trans (le_max_left _ _))
  · by_cases c2 : n.factorization 3 % 8 = 4
    · have hf : 41 ∣ n := forced_dvd (v := 2) (r := 41) hn Nat.prime_three h3n c2
        (by norm_num) (by norm_num) (by decide)
      exact (h2 n hn hsq hodd h5 h3d h9 hEven hTwo hRes hProd hSub hCard hLow hLow2 hUp hSimple c2 hf).trans
        ((le_max_right A1 A2).trans (le_max_left _ _))
    · by_cases c3 : n.factorization 3 % 16 = 8
      · have hf : 17 ∣ n := forced_dvd (v := 3) (r := 17) hn Nat.prime_three h3n c3
          (by norm_num) (by norm_num) (by decide)
        have hg : 193 ∣ n := forced_dvd (v := 3) (r := 193) hn Nat.prime_three h3n c3
          (by norm_num) (by norm_num) (by decide)
        exact (h3 n hn hsq hodd h5 h3d h9 hEven hTwo hRes hProd hSub hCard hLow hLow2 hUp hSimple c3 hf hg).trans
          ((le_max_left A3 A4).trans (le_max_right _ _))
      · have hdiv : 16 ∣ n.factorization 3 := Nat.dvd_of_mod_eq_zero (by omega)
        exact (h4 n hn hsq hodd h5 h3d h9 hEven hTwo hRes hProd hSub hCard hLow hLow2 hUp hSimple hdiv).trans
          ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1_H2_R1
