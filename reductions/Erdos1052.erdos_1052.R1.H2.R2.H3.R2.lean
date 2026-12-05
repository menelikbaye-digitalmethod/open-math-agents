import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2

/-!
# Exact two-adic balance, 1-mod-8 prime valuation = 1 & lower bound 17, and mod-4 weight for R1.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H3` (`4 ∣ a` branch, where every prime `q ∣ 2 ^ a + 1`
satisfies `q % 8 = 1`) into four steps:
- `H1`: exact 2-adic valuation balance `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, v_2(1 + p ^ e_p)`.
- `H2`: every prime `q ∣ 2 ^ a + 1` satisfies `q ∈ n.primeFactors.erase 2`, `17 ≤ q`, and
  `(1 + q ^ n.factorization q).factorization 2 = 1` unconditionally (since `q ≡ 1 (mod 8)`).
- `H3`: Subbarao-Warren mod-4 weight bound `(S.filter (· % 4 = 3)).card + S.card + R.card ≤ a + 1`
  and `1 ≤ R.card`.
- `H4`: uniform bound `padicValNat 2 n ≤ A` given these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

/-- Exact two-adic valuation balance over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Every prime divisor `q ∣ 2 ^ a + 1` in the `4 ∣ a` branch lies in `n.primeFactors.erase 2`,
satisfies `17 ≤ q`, and contributes exactly `1` to the 2-adic valuation sum. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1

/-- Subbarao-Warren mod-4 weight inequality and nonemptiness of repeated odd primes `R`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 ∧ 1 ≤ R.card

/-- Uniform bound on `padicValNat 2 n` in the `0 mod 4` branch given exact 2-adic balance,
`q ≥ 17` with `v_2(1 + q ^ e_q) = 1` for all `q ∣ 2 ^ a + 1`, and the mod-4 weight bound. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn hnsq ha1 h4a hnot3 hnot5 hq8 => ?_⟩
  obtain ⟨hsum2, hge1⟩ := h1 n hn
  have hqinfo := h2 n hn hq8
  obtain ⟨hwt, hR1⟩ := h3 n hn hnsq hsum2 hge1
  exact hA n hn hnsq ha1 h4a hnot3 hnot5 hq8 hsum2 hqinfo hwt hR1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2
