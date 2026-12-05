import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3

/-!
# Split unitary balance and repeated-prime cross-divisibility for R1.H2.R1.H1.R3.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2` into three steps:
- `H1`: `1 ≤ padicValNat 2 n`, split unitary balance over `{2}`, `S`, and `P`, and
  `S.card + P.card ≤ padicValNat 2 n + 1`.
- `H2`: `2 ^ a + 1 ∣ n / 2 ^ a` and coprime cross-divisibility of every `q ^ e_q` (`q ∈ S`).
- `H3`: uniform bound `padicValNat 2 n ≤ A₂` carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1

/-- `1 ≤ a`, exact split unitary balance over `{2}`, `S`, and `P`, and `S.card + P.card ≤ a + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n ∧
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) ∧
    S.card + P.card ≤ padicValNat 2 n + 1

/-- Odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` and repeated-prime cross-divisibility. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))

/-- Uniform bound on `padicValNat 2 n` carrying split balance, prime count, and cross-divisibility. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hnot hdec hsq hsimp hdvd => ?_⟩
  obtain ⟨ha1, hbal, hcnt⟩ := h1 n hn S hS
  obtain ⟨hodd, hcross⟩ := h2 n hn ha1 S hS hbal
  exact hA n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 hcnt hodd hcross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1
