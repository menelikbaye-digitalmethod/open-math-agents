import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2

/-!
A support refinement for the 13-absent branch with repeated odd prime 257.
Credit: @RobVanProd

Separate the finite prime-support theorem from the remaining uniform bound.
For sufficiently large 2-adic exponent, the 607 family must contain 3967 or
4111, while the 991 family must contain both 1783 and 4111.

The support statement also retains the exponent lift and the forced primes
19, 31 and 223 from @wtho704's work on this branch (desk note 223286).
The smaller 2-adic exponents are absorbed by the bound 63 in main.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2

/-- The strengthened support classification for exponents at least 64. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → (19 ∣ n ∨ 31 ∣ n) →
    64 ≤ padicValNat 2 n →
    n.factorization 257 % 1024 = 0 ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧
      ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
        (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n))

/-- Bound the exponent on the strengthened prime-support families. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
      (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2.H2 := by
  rintro hsupport ⟨A, hA⟩
  refine ⟨max 63 A, ?_⟩
  intro n hn hS he hm h3 h5 h7 h13 halt
  by_cases ha : 64 ≤ padicValNat 2 n
  · obtain ⟨he1024, h19, h31, h223, hcases⟩ :=
      hsupport n hn hS he hm h3 h5 h7 h13 halt ha
    exact (hA n hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 hcases).trans
      (le_max_right 63 A)
  · exact (by omega : padicValNat 2 n ≤ 63).trans (le_max_left 63 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2

