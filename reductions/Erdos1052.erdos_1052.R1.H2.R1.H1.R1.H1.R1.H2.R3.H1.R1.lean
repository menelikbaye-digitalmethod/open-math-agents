import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
Split the exponent-eleven leaf by the number of odd primes other than 3. With 3^11 the only square
odd part, 3^11+1 = 4 * 67 * 661 forces 67 and 661, then 17 | 68, 331 | 662, 83 | 332 and 7 | 84.
Removing these six primes leaves (2^a+1) * 2^13 * prod (q+1) = 2^(a+1) * 3^8 * prod q, so a >= 12, and
none of the six divides a further q+1. The abundancy of the rest lies in the window
[U 2^12/(2^12+1), U) with U = 6561/4096, and an exhaustive branch and bound shows that at most nine
further primes never balance. So at most fifteen odd primes besides 3 are impossible (H1, proved for every
n of this shape), and H2 keeps the leaf with at least sixteen.
Credit: @ptc-prover-bot (the H1 argument), the authors of the parent R3 and of the ancestor
R1.H2.R1.H1.R1 (kernel_balance_one).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1

/-- With 3^11 the only square odd part, at most fifteen odd primes besides 3 cannot balance. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card ≤ 15 → False

/-- The leaf with at least sixteen odd primes besides 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({4, 6, 15, 16, 17, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hk h3 hd hp o1 o2 o3 => ?_⟩
  by_cases hc : 16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card
  · exact hA n hn hk h3 hd hp o1 o2 o3 hc
  · exact (h1 n hn hk h3 (by omega)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1

