import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2

/-!
# Exact two-adic valuation decomposition, 3-component parity, and mod-4 weight for R1.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H1` (odd 2-adic exponent branch with `3 ∣ n`) via
exact 2-adic valuation accounting:
- `H1`: `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2`,
  with every odd prime term at least `1`.
- `H2`: `3 ∈ n.primeFactors`, odd exponent at `3` yields `2 ≤ v_2(1 + 3 ^ e_3)`, and even
  exponent at `3` yields `v_2(1 + 3 ^ e_3) = 1`.
- `H3`: Subbarao-Warren mod-4 weight inequality `(S.filter (· % 4 = 3)).card + S.card + R.card ≤ a + 1`
  together with `1 ≤ R.card`.
- `H4`: uniform bound `padicValNat 2 n ≤ A` given these exact 2-adic invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2

/-- Exact two-adic valuation identity over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Parity-controlled 2-adic valuation of the forced factor `1 + 3 ^ n.factorization 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    3 ∈ n.primeFactors ∧
    (Odd (n.factorization 3) → 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2) ∧
    (Even (n.factorization 3) → (1 + 3 ^ n.factorization 3).factorization 2 = 1)

/-- Subbarao-Warren mod-4 weight inequality and nonemptiness of repeated odd primes `R`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 ∧ 1 ≤ R.card

/-- Uniform bound on `padicValNat 2 n` under exact 2-adic valuation balance, `3`-component
parity, and the Subbarao-Warren mod-4 weight inequality. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (Odd (n.factorization 3) → 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2) →
    (Even (n.factorization 3) → (1 + 3 ^ n.factorization 3).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn hnsq hodd h3n hq8 => ?_⟩
  obtain ⟨hsum2, hge1⟩ := h1 n hn
  obtain ⟨_, h3odd, h3even⟩ := h2 n hn h3n
  obtain ⟨hwt, hR1⟩ := h3 n hn hnsq hsum2 hge1
  exact hA n hn hnsq hodd h3n hq8 hsum2 h3odd h3even hwt hR1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2
