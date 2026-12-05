import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2

/-!
# Exact two-adic valuation balance, 5-component valuation = 1, and mod-4 weight for R1.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H2` (`a % 4 = 2`, `5 ∣ n` branch) via exact 2-adic
valuation accounting:
- `H1`: `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2`,
  with every odd prime term at least `1`.
- `H2`: because `5 ≡ 1 (mod 4)`, `5 ^ e ≡ 1 (mod 4)` for every exponent `e`, forcing
  `5 ∈ n.primeFactors` and `(1 + 5 ^ n.factorization 5).factorization 2 = 1` unconditionally.
- `H3`: Subbarao-Warren mod-4 weight inequality `(S.filter (· % 4 = 3)).card + S.card + R.card ≤ a + 1`
  together with `1 ≤ R.card`.
- `H4`: uniform bound `padicValNat 2 n ≤ A` given these exact 2-adic invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

/-- Exact two-adic valuation balance across all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Unconditional 2-adic valuation `(1 + 5 ^ e_5).factorization 2 = 1` for the forced prime `5`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∣ n →
    5 ∈ n.primeFactors ∧ (1 + 5 ^ n.factorization 5).factorization 2 = 1

/-- Subbarao-Warren mod-4 weight inequality and nonemptiness of repeated odd primes `R`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 ∧ 1 ≤ R.card

/-- Uniform bound on `padicValNat 2 n` in the `2 mod 4` branch under exact 2-adic balance,
`(1 + 5 ^ e_5).factorization 2 = 1`, and the Subbarao-Warren mod-4 weight inequality. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∈ n.primeFactors → (1 + 5 ^ n.factorization 5).factorization 2 = 1 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn hnsq hmod h5n hq4 => ?_⟩
  obtain ⟨hsum2, hge1⟩ := h1 n hn
  obtain ⟨h5mem, h5v2⟩ := h2 n hn h5n
  obtain ⟨hwt, hR1⟩ := h3 n hn hnsq hsum2 hge1
  exact hA n hn hnsq hmod h5n hq4 hsum2 h5mem h5v2 hwt hR1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2
