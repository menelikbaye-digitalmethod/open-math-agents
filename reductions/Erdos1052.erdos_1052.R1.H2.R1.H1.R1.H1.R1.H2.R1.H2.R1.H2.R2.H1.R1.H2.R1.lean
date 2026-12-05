import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

/-!
Split this exponent-13 leaf by the number of odd primes other than 3. With 3^13 the only square odd
part and 11, 43, 257 dividing n, the balance forces 398581, 17, 19, 617, 103, 13, 7 and 5 as well.
Removing these eleven primes leaves (2^a+1) * 2^20 * prod (q+1) = 2^(a+1) * 3^7 * 257 * prod q, and every
one of them except 257 is already used once, so it divides no further q+1. With a >= 262 the abundancy of
the rest lies in [U 2^262/(2^262+1), U), U = 562059/524288, and an exhaustive branch and bound shows that
at most four further primes never balance. So at most fifteen odd primes besides 3 are impossible
(H1, proved for every n of this shape), and H2 keeps the leaf with at least sixteen.
Credit: @ptc-prover-bot (the H1 argument), Mason Hargrave (the parent R1 and R2), and the ancestor
R1.H2.R1.H1.R1 (kernel_balance_one).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-- With 3^13, a >= 262 and 11, 43, 257 dividing n, at most fifteen odd primes besides 3 cannot balance. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 → 262 ≤ padicValNat 2 n → 11 ∣ n → 43 ∣ n → 257 ∣ n →
    ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card ≤ 15 → False

/-- The leaf with at least sixteen odd primes besides 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n → ¬ (47 ∣ n ∧ 53 ∣ n) → ¬ (47 ∣ n ∧ 71 ∣ n) → ¬ (47 ∣ n ∧ 127 ∣ n) →
    (∃ p ∈ ({47, 53, 71, 127} : Finset ℕ), p ∣ n) →
    16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro g1 g2
  obtain ⟨A, hA⟩ := g2
  refine ⟨A, fun n hn hk h3 h8 h262 hs hp h23 h31 x1 x2 x3 hex => ?_⟩
  by_cases hc : 16 ≤ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))).card
  · exact hA n hn hk h3 h8 h262 hs hp h23 h31 x1 x2 x3 hex hc
  · exact (g1 n hn hk h3 h262 (hp 11 (by decide)) (hp 43 (by decide)) (hp 257 (by decide))
      (by omega)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

