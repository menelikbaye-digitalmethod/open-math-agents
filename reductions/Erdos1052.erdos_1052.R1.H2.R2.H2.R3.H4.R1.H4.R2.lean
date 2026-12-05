import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1

/-!
# Unitary Cross-Divisibility, 2-Adic Balance, and Parity-Collapsed Exponentiation (`R2`)
# for `Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4`

Credit: @tsik2011-dev

We split `OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1.H4` into:
1. `H1`: Unitary odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, exact 2-adic balance
   `∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ e_p) = a + 1`, and repeated-prime
   cross-divisibility `z ^ e_z ∣ ∏ p ∈ n.primeFactors.erase z, (1 + p ^ e_p)`.
2. `H2`: Odd-prime power 2-adic valuation parity collapse:
   `Even e → padicValNat 2 (1 + q ^ e) = 1` and
   `Odd e → (1 + q) ∣ (1 + q ^ e) ∧ padicValNat 2 (1 + q ^ e) = padicValNat 2 (1 + q)`.
3. `H3`: The `n.factorization 5 = 1` branch bound carrying these invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2

open scoped BigOperators

/-- Unitary odd-part divisibility, 2-adic balance, and repeated-prime cross-divisibility. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    ∀ z : ℕ, z.Prime → z ≠ 2 → z ^ 2 ∣ n →
      z ^ n.factorization z ∣
        ∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p)

/-- Odd-prime power 2-adic valuation parity collapse. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 →
    (Even e → padicValNat 2 (1 + q ^ e) = 1) ∧
    (Odd e → (1 + q) ∣ (1 + q ^ e) ∧ padicValNat 2 (1 + q ^ e) = padicValNat 2 (1 + q))

/-- Subcase `v_5(n) = 1` carrying 2-adic balance, repeated-prime cross-divisibility, and parity collapse. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 4 = 2 → n.factorization 5 = 1 →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ^ 2 ∣ n →
      r ^ n.factorization r ∣ ∏ p ∈ n.primeFactors.erase r, (1 + p ^ n.factorization p)) →
    (∀ q ∈ n.primeFactors.erase 2,
      (Even (n.factorization q) → padicValNat 2 (1 + q ^ n.factorization q) = 1) ∧
      (Odd (n.factorization q) →
        (1 + q) ∣ (1 + q ^ n.factorization q) ∧
          padicValNat 2 (1 + q ^ n.factorization q) = padicValNat 2 (1 + q))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1.H4 := by
  intro h1 h2 ⟨A, hA⟩
  refine ⟨A, fun n hn hmod h5 hexr hq4 hrat hsub hcard h43 => ?_⟩
  obtain ⟨_, hodd, hbal, hcross⟩ := h1 n hn
  exact hA n hn hmod h5 hexr hq4 hrat hsub hcard h43 hodd hbal
    (fun r hr hr2 _ hrsq => hcross r hr hr2 hrsq)
    (fun q hq => h2 q (n.factorization q)
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
      (Finset.ne_of_mem_erase hq))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2
