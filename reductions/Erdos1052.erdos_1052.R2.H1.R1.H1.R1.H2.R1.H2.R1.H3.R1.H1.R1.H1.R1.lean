import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1
-- Credit: @muhuuh
-- Splits the uniform bound on p^j into (1) a uniform bound on the Fermat index k, and
-- (2) for each fixed Fermat prime factor p, a bound on the exponent j of p in the odd part of v₂(n).
-- Since p ∣ F_k gives p ≤ F_k ≤ F_K, only the finitely many primes p ≤ F_K occur, and main
-- combines their exponent bounds into one uniform bound on p^j.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-- The Fermat index k is uniformly bounded in this configuration. -/
def H1 : Prop := ∃ K : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    p % 3 = 2 → ¬ 3 ∣ n →
    j+1 ≤ (n.primeFactors.filter fun r => r≠2 ∧ 2≤n.factorization r).card →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    k ≤ K

/-- For each fixed prime p ≡ 2 (mod 3), the exponent j of p in the odd part of v₂(n) is bounded. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 3 = 2 → ∃ B : ℕ, ∀ n k u j : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
    p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j → ¬ 3 ∣ n →
    j+1 ≤ (n.primeFactors.filter fun r => r≠2 ∧ 2≤n.factorization r).card →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    j ≤ B

/-- A prime factor of the k-th Fermat number is at most the K-th Fermat number once k ≤ K. -/
theorem fermat_factor_le {p k K : ℕ} (fermat : p ∣ Nat.fermatNumber k) (kK : k ≤ K) :
    p ≤ Nat.fermatNumber K :=
  (Nat.le_of_dvd (by have := Nat.three_le_fermatNumber k; omega) fermat).trans
    (Nat.fermatNumber_mono kK)

/-- Finitely many exponent bounds, one per base below M, give one bound for all p^j. -/
theorem finite_combine {M p j : ℕ} (B : ℕ → ℕ) (pp : 0 < p) (pM : p ≤ M) (jB : j ≤ B p) :
    p ^ j ≤ ∑ q ∈ Finset.range (M + 1), q ^ B q :=
  calc p ^ j ≤ p ^ B p := Nat.pow_le_pow_right pp jB
    _ ≤ ∑ q ∈ Finset.range (M + 1), q ^ B q :=
      Finset.single_le_sum (f := fun q => q ^ B q) (fun q _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨K, hK⟩ hJ
  choose! B hB using hJ
  refine ⟨∑ q ∈ Finset.range (Nat.fermatNumber K + 1), q ^ B q, ?_⟩
  intro n k u hn simple six hk hu a p j prime fermat div lift positive p3 no3 count ranks
  have kK : k ≤ K :=
    hK n k u hn simple six hk hu a p j prime fermat div lift positive p3 no3 count ranks
  have jB : j ≤ B p :=
    hB p prime p3 n k u j hn simple six hk hu a fermat div lift positive no3 count ranks
  exact finite_combine B prime.pos (fermat_factor_le fermat kK) jB

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
