import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

/-!
# Split 2-adic balance, repeated-prime mod-4 surplus, and odd-demand divisibility for Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3` into three steps:
- `H1`: `1 ≤ a`, split 2-adic valuation balance over `R` and `S`, and `2 ≤ v_2(1 + q ^ e_q)` for
  `q ∈ R` with `q % 4 = 3 ∧ Odd (n.factorization q)`.
- `H2`: refined `R`-class mod-4 weight inequality and odd-demand divisibility of simple prime shifts.
- `H3`: target bound carrying these 2-adic and odd-demand invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3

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

/-- Target bound carrying the refined `R`-class mod-4 weight inequality and odd-demand divisibility. -/
def H3 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 hp1 hp2
  obtain ⟨K, hB⟩ := h3 hp1 hp2
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨ha1, hsumRS, hgeR, hgeS, hR3⟩ := h1 n hn
  obtain ⟨hRwt, hodd_dem⟩ := h2 n hn ha1 hsumRS hgeR hgeS hR3
  exact hB n hn hRwt hodd_dem

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3
