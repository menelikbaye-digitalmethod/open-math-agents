import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H2
-- Credit: @eilamc14
-- The case padicValNat 2 n = 32 is immediate (the bound is 32).
-- The remaining valuation, still 32 mod 64 and at least 96, splits on 641:
--   H1: 641 is repeated;
--   H2: 641 is the simple witness and is not repeated.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R2

theorem min_mod64_residue (a : ℕ) (hmod : a % 64 = 32) (hne : a ≠ 32) : 96 ≤ a := by omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (641 = q ∨ 641 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 641 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
  641 ∈ S → padicValNat 2 n % 64 = 32 → padicValNat 2 n ≠ 32 → 6700417 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (641 = q ∨ 641 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 641 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    641 ∉ S → padicValNat 2 n % 64 = 32 → padicValNat 2 n ≠ 32 → 6700417 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 32 (max A1 A2), fun n hn S hS hcard hna h3 h2a hq_ex hsrc hqr2 hqr72 ha64 h670 => ?_⟩
  obtain ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, h641or, h641par⟩ := hq_ex
  rcases eq_or_ne (padicValNat 2 n) 32 with heq32 | hne32
  · omega
  · rcases h641or with h641q | h641S
    · subst h641q
      have hn0 : n ≠ 0 := hn.2.ne'
      have h641notS : 641 ∉ S := by
        rintro hmem
        have hsq := ((hS 641).mp hmem).2.2
        have hqp := Nat.prime_of_mem_primeFactors hqpf
        have hge : 2 ≤ n.factorization 641 := (hqp.pow_dvd_iff_le_factorization hn0).mp hsq
        omega
      have hbound :=
        hA2 n hn S hS hcard hna h3 h2a
          ⟨641, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, Or.inl rfl, h641par⟩
          hsrc hqr2 hqr72 h641notS ha64 hne32 h670
      omega
    · have hbound :=
        hA1 n hn S hS hcard hna h3 h2a
          ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, Or.inr h641S, h641par⟩
          hsrc hqr2 hqr72 h641S ha64 hne32 h670
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R2