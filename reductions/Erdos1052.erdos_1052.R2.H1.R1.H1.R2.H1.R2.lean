import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

/-!
# Exact 2-adic valuation balance and Fermat factor support embedding for R2.H1.R1.H1.R2.H1

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1` into three steps:
- `H1`: exact 2-adic valuation identity `a + 1 = ∑ p ∈ n.primeFactors.erase 2, v_2(1 + p ^ e_p)`
  with every odd prime contributing at least `1`.
- `H2`: `(2 ^ (2 ^ a.factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2`,
  `5 ≤ 2 ^ (2 ^ a.factorization 2) + 1`, and `Odd (2 ^ (2 ^ a.factorization 2) + 1)`.
- `H3`: uniform bound on `Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1)` carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2

/-- Exact 2-adic valuation sum identity over `n.primeFactors.erase 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Prime-support embedding, lower bound `≥ 5`, and oddness of the Fermat factor `2^(2^v_2(a)) + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.factorization 2 → 1 ≤ (n.factorization 2).factorization 2 →
    (2 ^ (2 ^ (n.factorization 2).factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    5 ≤ 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1 ∧
    Odd (2 ^ (2 ^ (n.factorization 2).factorization 2) + 1)

/-- Uniform bound on `Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1)` carrying exact 2-adic balance
and Fermat prime support embedding. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ a.factorization 2 →
    a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (2 ^ (2 ^ a.factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    5 ≤ 2 ^ (2 ^ a.factorization 2) + 1 →
    Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1) ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha4 hev
  obtain ⟨hsum2, _⟩ := h1 n hn ha4
  obtain ⟨hsub, h5, _⟩ := h2 n hn ha4 hev
  exact hA n hn hS hR ha4 hev hsum2 hsub h5

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2
