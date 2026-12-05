import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1

/-!
In the two-repeat branch of #51743 put e=v5(n). An inert odd prime in
1+5^e must satisfy the base-5 Wieferich congruence, even if it divides e.
Fifteen consecutive exact two-adic valuations of e are impossible. In the
two low cases, explicit odd factors are excluded and divisibility by 3 or
7 in the odd part forces the second repeated prime into short lists.
The large case forces at least 183231 decimal digits in n.

All three residuals retain the binary seed restrictions of the parent.
Its long excluded-divisor list follows from SimpleThreeLayers.excluded_divisors
under their shared hypotheses. The two-repeat source argument uses the
project's divisibility and simple-prime propagation lemmas.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H1_R1

/-- Structural theorem on the unitary component at 5. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), let e := n.factorization 5
    Erdos1052.IsUnitaryPerfect n →
    (∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) →
    (∀ q∈n.primeFactors,q≠2 → n.factorization q=1 → q%3≠2) →
    5∈S → S.card=2 → e%2=0 →
    (∀ q : ℕ,q.Prime → q≠2 → q%3=2 → q∣1+5^e → 5^(q-1) ≡ 1 [MOD q^2]) ∧
    ((e%4=2 ∧
      (∀ d∈[5,9,11,13,17,19,37,41,43,47,49,53,61,67,71,73,79,83,89,97,101,107,109,113,127,131,139,149,151,157,163,167,173,179,181,191,193,197,199],¬d∣e/2) ∧
      (3∣e/2 → ∃ z∈[601,43,11],z∈S ∧ z≠5) ∧
      (7∣e/2 → ∃ z∈[234750601,5953,229,23],z∈S ∧ z≠5)) ∨ (e%8=4 ∧
      (∀ d∈[5,9,13,17,19,23,29,37,41,43,47,49,53,59,71,73,79,89,97,101,103,107,109,113,121,127,137,149,157,163,167,173,179,181,193,197],¬d∣e/4) ∧
      (3∣e/4 → ∃ z∈[390001,109,11],z∈S ∧ z≠5) ∧
      (7∣e/4 → ∃ z∈[59509429687890001,29754714843945001,83],z∈S ∧ z≠5)) ∨ (262144∣e ∧ 10^183230≤n ∧ ∀ q : ℕ,q.Prime → q≠2 → q∣1+5^e → q%524288=1))

/-- Bound the binary exponent when the exponent is twice an odd number. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization 5
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    n.factorization 3 = 1 → a % 6 = 1 → 19 ≤ a →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      a →
    5 ∈ S → e % 2 = 0 →
    (e % 4 = 2 → 13 ∣ n) → (e % 8 = 4 → 313 ∣ n) →
    (5 ∣ a → 11 ∈ S) → (7 ∣ a → 43 ∣ n) →
    (11 ∣ a → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card = 2 → (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 61 ≤ p) →
    (∀ p : ℕ, p.Prime → p ∣ a → p%3=1) →
    (∀ q : ℕ, q.Prime → q%3=2 → q ∣ 2^(a)+1 → 2^(q-1) ≡ 1 [MOD q^2]) →
    (∀ k : ℕ, a ≠ 7^k) →
    (∀ p ∈ [7,13,19,31,37,43], ∀ q ∈ [7,13,19,31,37,43],
      p ∣ a → q ∣ a → p=q) →
    (∀ q : ℕ,q.Prime → q≠2 → q%3=2 → q∣1+5^e → 5^(q-1) ≡ 1 [MOD q^2]) →
    (e%4=2 ∧
      (∀ d∈[5,9,11,13,17,19,37,41,43,47,49,53,61,67,71,73,79,83,89,97,101,107,109,113,127,131,139,149,151,157,163,167,173,179,181,191,193,197,199],¬d∣e/2) ∧
      (3∣e/2 → ∃ z∈[601,43,11],z∈S ∧ z≠5) ∧
      (7∣e/2 → ∃ z∈[234750601,5953,229,23],z∈S ∧ z≠5)) → a≤A

/-- Bound the binary exponent when the exponent is four times an odd number. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization 5
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    n.factorization 3 = 1 → a % 6 = 1 → 19 ≤ a →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      a →
    5 ∈ S → e % 2 = 0 →
    (e % 4 = 2 → 13 ∣ n) → (e % 8 = 4 → 313 ∣ n) →
    (5 ∣ a → 11 ∈ S) → (7 ∣ a → 43 ∣ n) →
    (11 ∣ a → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card = 2 → (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 61 ≤ p) →
    (∀ p : ℕ, p.Prime → p ∣ a → p%3=1) →
    (∀ q : ℕ, q.Prime → q%3=2 → q ∣ 2^(a)+1 → 2^(q-1) ≡ 1 [MOD q^2]) →
    (∀ k : ℕ, a ≠ 7^k) →
    (∀ p ∈ [7,13,19,31,37,43], ∀ q ∈ [7,13,19,31,37,43],
      p ∣ a → q ∣ a → p=q) →
    (∀ q : ℕ,q.Prime → q≠2 → q%3=2 → q∣1+5^e → 5^(q-1) ≡ 1 [MOD q^2]) →
    (e%8=4 ∧
      (∀ d∈[5,9,13,17,19,23,29,37,41,43,47,49,53,59,71,73,79,89,97,101,103,107,109,113,121,127,137,149,157,163,167,173,179,181,193,197],¬d∣e/4) ∧
      (3∣e/4 → ∃ z∈[390001,109,11],z∈S ∧ z≠5) ∧
      (7∣e/4 → ∃ z∈[59509429687890001,29754714843945001,83],z∈S ∧ z≠5)) → a≤A

/-- Bound the binary exponent when the exponent is divisible by 262144. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization 5
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    n.factorization 3 = 1 → a % 6 = 1 → 19 ≤ a →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      a →
    5 ∈ S → e % 2 = 0 →
    (e % 4 = 2 → 13 ∣ n) → (e % 8 = 4 → 313 ∣ n) →
    (5 ∣ a → 11 ∈ S) → (7 ∣ a → 43 ∣ n) →
    (11 ∣ a → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card = 2 → (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 61 ≤ p) →
    (∀ p : ℕ, p.Prime → p ∣ a → p%3=1) →
    (∀ q : ℕ, q.Prime → q%3=2 → q ∣ 2^(a)+1 → 2^(q-1) ≡ 1 [MOD q^2]) →
    (∀ k : ℕ, a ≠ 7^k) →
    (∀ p ∈ [7,13,19,31,37,43], ∀ q ∈ [7,13,19,31,37,43],
      p ∣ a → q ∣ a → p=q) →
    (∀ q : ℕ,q.Prime → q≠2 → q%3=2 → q∣1+5^e → 5^(q-1) ≡ 1 [MOD q^2]) →
    (262144∣e ∧ 10^183230≤n ∧ ∀ q : ℕ,q.Prime → q≠2 → q∣1+5^e → q%524288=1) → a≤A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1.H1 := by
  rintro classify ⟨A,two⟩ ⟨B,four⟩ ⟨C,high⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn S hs three six lo par budget five ev root13 root313 seed5 seed7 seed11 sim evenS supply count big fac base2 _excluded pow7 pair
  obtain ⟨w,small|middle|large⟩ := classify n S hn hs sim five count ev
  · exact (two n hn S hs three six lo par budget five ev root13 root313 seed5 seed7 seed11 sim evenS supply count big fac base2 pow7 pair w small).trans (le_max_left _ _)
  · exact (four n hn S hs three six lo par budget five ev root13 root313 seed5 seed7 seed11 sim evenS supply count big fac base2 pow7 pair w middle).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (high n hn S hs three six lo par budget five ev root13 root313 seed5 seed7 seed11 sim evenS supply count big fac base2 pow7 pair w large).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H1_R1
