import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1

/-!
Split the leaf a % 4 = 0 of the exponent-seven case by the number of odd primes other than 3.
With 3^7 the only square odd part and a = v_2(n) >= 262, the balance forces 547 (from 3^7+1 = 4 * 547),
then 137 and 23. Removing them leaves (2^a+1) * 256 * prod (q+1) = 2^(a+1) * 243 * prod q, which puts the
abundancy of the rest in the window [U 2^262/(2^262+1), U) with U = 243/128. Each of 23, 137, 547 is used
once already, so no further q has q+1 divisible by one of them. An exhaustive branch and bound over
this window shows that at most ten further primes never balance. So at most thirteen odd primes besides 3
are impossible (H1, proved for every n of this shape), and H2 keeps the leaf with at least fourteen.
Credit: @ptc-prover-bot (the H1 argument), @zangetsu787 (the parent R1), @drdedge (the parent R3 and
the exponent-seven frontier), and the ancestor R1.H2.R1.H1.R1 for kernel_balance_one.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1

/-- With 3^7 and a >= 262, at most thirteen odd primes besides 3 cannot balance. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card ≤ 13 → False

/-- The leaf with at least fourteen odd primes besides 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 0 →
    14 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hk h3 h262 hd1 hd2 hodd h1291 hbig h4 => ?_⟩
  by_cases hc : 14 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card
  · exact hA n hn hk h3 h262 hd1 hd2 hodd h1291 hbig h4 hc
  · exact (h1 n hn hk h3 h262 (by omega)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1

