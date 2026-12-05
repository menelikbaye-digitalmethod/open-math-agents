import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R2.H1: the unitary divisor product of 2 ^ a * c is (1 + 2 ^ a) times that of c; when the latter is at least 2 c the left side of the balance equation is strictly larger than the right side

namespace OMA.P_Erdos1052_abundant

-- For odd c and a ≥ 1 the unitary divisor product of 2 ^ a * c splits as (1 + 2 ^ a) times that of c.
theorem usplit (c a : ℕ) (hc : Odd c) (ha : 1 ≤ a) :
    ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h2c : ¬ 2 ∣ c := by
    rw [Nat.odd_iff] at hc
    omega
  have hf : ∀ q, (2 ^ a * c).factorization q = (if 2 = q then a else 0) + c.factorization q := by
    intro q
    rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Nat.prime_two.factorization_pow,
      Finsupp.add_apply, Finsupp.single_apply]
  have hPF : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero a two_ne_zero) hc0,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.insert_eq]
  have h2n : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  rw [hPF, Finset.prod_insert h2n, hf 2, if_pos rfl, Nat.factorization_eq_zero_of_not_dvd h2c,
    add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : ¬ 2 = q := fun h => h2n (h ▸ hq)
  rw [hf q, if_neg hq2, zero_add]

-- If the unitary divisor product of c is at least 2 c, the left side of the balance equation is strictly larger than the right side.
theorem abundant : ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    2 * c ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      False := by
  intro c hc _ _ h225 hsig a S b u ha _ _ hSp hbal _
  have hu : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    usplit c a hc (by omega)
  have hb : b = 2 ^ a * c := rfl
  rw [hu, hb] at hbal
  have hYZ : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod (fun p _ => Nat.zero_le p) (fun p _ => Nat.le_add_left p 1)
  have hZ : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hSp p hp).1.pos)
  have h1 : (2 * c) * ∏ p ∈ S, p ≤
      (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) :=
    Nat.mul_le_mul hsig hYZ
  have h2 : 0 < (2 * c) * ∏ p ∈ S, p := Nat.mul_pos (by omega) hZ
  have h3 := Nat.mul_le_mul_left (1 + 2 ^ a) h1
  nlinarith [h3, h2, hbal]

end OMA.P_Erdos1052_abundant

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2.H1 :=
  OMA.P_Erdos1052_abundant.abundant
