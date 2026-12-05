import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

/-!
# Exact 2-adic valuation balance and kernel-prime mod-24 valuation constraints for R1.H2.R1.H2.R3.H1

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1` into three steps:
- `H1`: exact 2-adic valuation identity `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, v_2(1 + p ^ e_p)`
  with every odd prime term at least `1`.
- `H2`: for the forced mod-24 kernel prime `z ∈ S` (`137 ≤ z`, `z % 24 = 17`, `2 * a ∣ z - 1`)
  and `n.factorization 3 = 1`, we have `(1 + z ^ e_z).factorization 2 = 1`,
  `(1 + 3 ^ e_3).factorization 2 = 2`, and `2 * padicValNat 2 n + 1 ≤ z`.
- `H3`: uniform bound `padicValNat 2 n ≤ A₁` carrying these 2-adic and lower-bound invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2

/-- Exact two-adic valuation balance over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Exact 2-adic valuations at `z` (`z % 24 = 17`) and `3` (`e_3 = 1`), plus the linear lower
bound `2 * padicValNat 2 n + 1 ≤ z`. -/
def H2 : Prop :=
  ∀ n z : ℕ, n.factorization 3 = 1 → 137 ≤ z → z % 24 = 17 → 2 * padicValNat 2 n ∣ z - 1 →
    (1 + z ^ n.factorization z).factorization 2 = 1 ∧
    (1 + 3 ^ n.factorization 3).factorization 2 = 2 ∧
    2 * padicValNat 2 n + 1 ≤ z

/-- Uniform bound on `padicValNat 2 n` in the Fermat-power branch equipped with the exact
2-adic sum identity and `2 * a + 1 ≤ z`, `v_2(1 + z ^ e_z) = 1`, `v_2(1 + 3 ^ e_3) = 2`. -/
def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z) →
    padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA₁⟩ := h3
  refine ⟨A₁, fun n hn hnsq S hS hS128 hSprod ha4 h4a hord h3 hz => ?_⟩
  obtain ⟨hsum2, _⟩ := h1 n hn ha4
  obtain ⟨z, hzS, hzpr, hz137, hz24, hzdvd, hzsub, hzev⟩ := hz
  obtain ⟨hzv2, _, hzl⟩ := h2 n z h3 hz137 hz24 hzsub
  exact hA₁ n hn hnsq S hS hS128 hSprod ha4 h4a hord h3 hsum2
    ⟨z, hzS, hzpr, hz137, hz24, hzdvd, hzsub, hzev, hzv2, hzl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2
