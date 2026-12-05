import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1

/-!
# Unitary Product, Dyadic Factor Transfer, and Mod-4 2-adic Surplus Reduction

Reduces the odd-prime-factor bound for unitary perfect numbers with at least 7 prime factors
into four components:
1. H1: Subbarao-Warren unitary divisor product formula and parity (every unitary perfect number
   is even and satisfies ∏ (1 + p ^ v_p(n)) = 2 * n).
2. H2: Dyadic factor transfer (2 ^ v_2(n) + 1 divides the odd part n / 2 ^ v_2(n)) and exact
   2-adic valuation balance across the odd prime powers of n.
3. H3: Mod-4 2-adic surplus bound, showing that odd prime factors plus odd-exponent primes
   congruent to 3 mod 4 are bounded by v_2(n) + 1.
4. H4: The remaining open bound on the number of odd prime factors under these invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

/-- Every unitary perfect number is positive, even, and satisfies the unitary product equation. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 1 ≤ padicValNat 2 n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Dyadic factor transfer to the odd part and exact 2-adic valuation balance. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n) ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1)

/-- Refined Subbarao-Warren cardinality bound accounting for primes 3 mod 4 with odd exponent. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1

/-- Open core: uniform bound on odd prime factors given the unitary, dyadic, and mod-4 invariants. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    0 < n → 1 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    (n / 2 ^ padicValNat 2 n).primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨K, hK⟩ := h4
  refine ⟨K, fun n hn h7 => ?_⟩
  obtain ⟨hpos, ha, hprod⟩ := h1 n hn
  obtain ⟨hdvd, hsum⟩ := h2 n hpos ha hprod
  have hcard := h3 n hpos hsum
  exact hK n hn h7 hpos ha hprod hdvd hcard

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
