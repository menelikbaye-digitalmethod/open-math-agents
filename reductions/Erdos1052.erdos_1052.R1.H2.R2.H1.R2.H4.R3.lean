import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2

/-!
# Split 2-adic balance, repeated-prime mod-4 surplus, and odd-demand divisibility for Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4` into three steps:
- `H1`: `1 ≤ a`, split 2-adic valuation balance over `R` and `S`, and `2 ≤ v_2(1 + q ^ e_q)` for
  `q ∈ R` with `q % 4 = 3 ∧ Odd (n.factorization q)`.
- `H2`: refined `R`-class mod-4 weight inequality and odd-demand divisibility of simple prime shifts.
- `H3`: target bound `padicValNat 2 n ≤ A` carrying these 2-adic and odd-demand invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3

/-- Split 2-adic valuation balance over `R` and `S` with `2 ≤ v_2` on `3 (mod 4)` odd-exponent `q ∈ R`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) ∧
    (∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2) ∧
    (∀ p ∈ S, 1 ≤ (1 + p).factorization 2) ∧
    (∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2)

/-- Refined `R`-class mod-4 weight inequality and odd-demand divisibility over simple odd primes `S`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) →
    (∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2) →
    (∀ p ∈ S, 1 ≤ (1 + p).factorization 2) →
    (∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2) →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 ∧
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)

/-- Uniform bound on `padicValNat 2 n` carrying the refined `R`-class mod-4 weight inequality
and odd-demand divisibility. -/
def H3 : Prop :=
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
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H4 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, ?_⟩
  intro n hn hnsq hodd h3n hq8
  dsimp only
  intro hsum2 h3odd h3even hwt hR1
  obtain ⟨ha1', hsumRS, hgeR, hgeS, hR3⟩ := h1 n hn
  obtain ⟨hRwt, hodd_dem⟩ := h2 n hn ha1' hsumRS hgeR hgeS hR3
  exact hA n hn hnsq hodd h3n hq8 hsum2 h3odd h3even hwt hR1 hRwt hodd_dem

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3
