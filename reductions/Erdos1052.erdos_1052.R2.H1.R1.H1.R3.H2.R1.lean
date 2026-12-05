import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3

/-!
# Split unitary balance and repeated-prime cross-divisibility for R2.H1.R1.H1.R3.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2` into three steps:
- `H1`: `3 ≤ n.factorization 2`, exact split unitary balance over `{2}`, `R`, `S`, and
  `S.card + R.card ≤ n.factorization 2 + 1`.
- `H2`: `2 ^ a + 1 ∣ n / 2 ^ a` and coprime cross-divisibility for every repeated odd prime `q ∈ R`.
- `H3`: target seed bound carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1

/-- `3 ≤ a`, exact split unitary balance over `{2}`, `R`, `S`, and `S.card + R.card ≤ a + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card →
    3 ≤ a ∧
    (1 + 2 ^ a) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) ∧
    S.card + R.card ≤ a + 1

/-- Odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` and repeated-prime cross-divisibility over `R`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    3 ≤ a →
    (1 + 2 ^ a) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    2 ^ a + 1 ∣ n / 2 ^ a ∧
    ∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ a) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))

/-- Target seed bound carrying `3 ≤ a`, `S.card + R.card ≤ a + 1`, `2 ^ a + 1 ∣ n / 2 ^ a`,
and repeated-prime cross-divisibility. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q), p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, ?_⟩
  intro n hn
  dsimp only
  intro hS
  obtain ⟨ha3, hbal, hcnt⟩ := h1 n hn hS
  obtain ⟨hodd, hcross⟩ := h2 n hn ha3 hbal
  exact hB n hn hS ha3 hcnt hodd hcross

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1
