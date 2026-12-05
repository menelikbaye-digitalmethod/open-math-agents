import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
Split the exponent-nineteen leaf by the number of odd primes other than 3. With 3^19 the only square
odd part, 3^19+1 = 4 * 2851 * 101917 forces 2851 and 101917, then 23 and 31 (2852), 131 and 389 (101918),
11 (132), 5 and 13 (390) and 7 (14). Removing these ten primes leaves
(2^a+1) * 2^23 * prod (q+1) = 2^(a+1) * 3^14 * prod q, so a >= 22, and none of the ten divides a further
q+1. The abundancy of the rest lies in the window [U 2^22/(2^22+1), U) with U = 4782969/4194304, and an
exhaustive branch and bound shows that at most six further primes never balance. So at most sixteen odd
primes besides 3 are impossible (H1, proved for every n of this shape), and H2 keeps the leaf with at least
seventeen.
Credit: @ptc-prover-bot (the H1 argument), the authors of the parent R3 and of the ancestor
R1.H2.R1.H1.R1 (kernel_balance_one).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H3_R1

/-- With 3^19 the only square odd part, at most sixteen odd primes besides 3 cannot balance. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card ≤ 16 → False

/-- The leaf with at least seventeen odd primes besides 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    (∀ d ∈ ({2, 5, 6, 7, 8, 9, 15, 16, 17, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) →
    17 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.H3 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hk h3 hd hp o1 => ?_⟩
  by_cases hc : 17 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card
  · exact hA n hn hk h3 hd hp o1 hc
  · exact (h1 n hn hk h3 (by omega)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H3_R1

