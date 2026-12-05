import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2

/-!
# Split unitary balance, cross-divisibility, and odd prime divisors of `p + 1` for R1.H2.R1.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2` (bounding non-Mersenne simple odd primes) into:
- `H1`: `4 ≤ padicValNat 2 n`, split unitary balance over `{2}`, `S`, `P = (n.primeFactors.erase 2) \ S`,
  and `S.card + P.card ≤ padicValNat 2 n + 1`.
- `H2`: `2 ^ a + 1 ∣ n / 2 ^ a`, repeated-prime cross-divisibility, and for every non-Mersenne
  simple odd prime `p`, the existence of an odd prime divisor `r ∣ p + 1`.
- `H3`: uniform bound on non-Mersenne simple odd primes carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2

/-- `4 ≤ a`, exact split unitary balance over `{2}`, `S`, `P`, and `S.card + P.card ≤ a + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := (n.primeFactors.erase 2) \ S
    4 ≤ padicValNat 2 n ∧
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) ∧
    S.card + P.card ≤ padicValNat 2 n + 1

/-- Odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, repeated-prime cross-divisibility, and odd
prime divisor existence for every non-Mersenne simple odd prime `p`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := (n.primeFactors.erase 2) \ S
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) ∧
    ∀ p ∈ P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2),
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ p + 1

/-- Uniform bound on non-Mersenne simple odd primes carrying split balance, cross-divisibility,
and odd-prime divisors of `p + 1`. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := (n.primeFactors.erase 2) \ S
    4 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∀ p ∈ P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2),
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ p + 1) →
    (P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn hnsq S hS hS128 hSprod h4a h3n hN => ?_⟩
  obtain ⟨ha4, hbal, hcnt⟩ := h1 n hn h4a S hS
  obtain ⟨hodd, hcross, hdiv⟩ := h2 n hn ha4 S hS hbal
  exact hK n hn hnsq S hS hS128 hSprod h4a h3n hN ha4 hcnt hodd hcross hdiv

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2
