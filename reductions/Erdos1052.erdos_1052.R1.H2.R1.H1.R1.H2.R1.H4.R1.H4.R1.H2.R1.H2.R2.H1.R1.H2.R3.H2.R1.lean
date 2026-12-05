import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R3.H2
-- Credit: @theopavlove

/-!
The bound splits on where the single copy of the prime 13 goes. With the sieve hypotheses of the
step, 13 can only divide n when some chain supplies it (13 never divides 2 ^ a + 1 unless 3 | a,
and the 12288 root class keeps it out of 23 ^ e + 1).

- H1 (13 is absent, so it can never supply): every p + 1 with p simple is free of 13 exactly as it
  is free of 5, and the frontier search from the seeds [3, 5] closes (195 kernel-checked calls).
- H2 (3 | a, so 13 | 2 ^ a + 1 consumes the copy of 13): this is the merged sibling certificate of
  `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.lean`
  verbatim: the seeds [3, 5, 7, 13] with 13 closed close the search in 73 kernel-checked calls.
- H3 (13 | n with 3 not dividing a): the copy of 13 is consumed by exactly one chain prime
  p + 1 (sieve s3 / s6 of the parent reduction), which keeps the near-solution chains through
  103 = 8 * 13 - 1, 823 = 8 * 103 - 1, ... alive; this residue stays open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3_H2_R1

/-- The residue `13 ∤ n`: the seed pair `[3, 5]` with both 3 and 5 closed as suppliers. -/ 
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 →
    (∀ q, q.Prime → q ≠ 2 → q ∣ 23 ^ n.factorization 23 + 1 → q % 12288 = 1) →
    padicValNat 2 n % 16 = 6 → 166 ≤ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n / 2) →
    3 ∣ n → 5 ∣ n →
    ¬ 13 ∣ n →
    padicValNat 2 n ≤ A

/-- The residue `3 ∣ a`: then `13 ∣ 2 ^ a + 1`, so the copy of 13 is spent and 13 never supplies. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 →
    (∀ q, q.Prime → q ≠ 2 → q ∣ 23 ^ n.factorization 23 + 1 → q % 12288 = 1) →
    padicValNat 2 n % 16 = 6 → 166 ≤ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n / 2) →
    3 ∣ n → 5 ∣ n →
    3 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

/-- The residue `13 ∣ n` with `3 ∤ a`: the copy of 13 feeds exactly one chain prime. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 →
    (∀ q, q.Prime → q ≠ 2 → q ∣ 23 ^ n.factorization 23 + 1 → q % 12288 = 1) →
    padicValNat 2 n % 16 = 6 → 166 ≤ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n / 2) →
    3 ∣ n → 5 ∣ n →
    13 ∣ n →
    ¬ 3 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n hn hS he hroot ha6 ha166 hd8 hno h3n h5n => ?_⟩
  by_cases h13 : 13 ∣ n
  · by_cases h3a : 3 ∣ padicValNat 2 n
    · have hb := h2 n hn hS he hroot ha6 ha166 hd8 hno h3n h5n h3a
      omega
    · have hb := h3 n hn hS he hroot ha6 ha166 hd8 hno h3n h5n h13 h3a
      omega
  · have hb := h1 n hn hS he hroot ha6 ha166 hd8 hno h3n h5n h13
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3_H2_R1
