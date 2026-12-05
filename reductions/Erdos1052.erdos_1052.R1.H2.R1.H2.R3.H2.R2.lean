import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

/-!
# Exact 2-adic valuation balance and strict Fermat odd-part divisibility for R1.H2.R1.H2.R3.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2` (composite odd-cofactor branch) into three steps:
- `H1`: exact 2-adic valuation identity `padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, v_2(1 + p ^ e_p)`
  with every odd prime term at least `1`.
- `H2`: exact valuations `(1 + z ^ e_z).factorization 2 = 1` (`z % 24 = 17`) and
  `(1 + 3 ^ e_3).factorization 2 = 2` (`e_3 = 1`), plus the strict Fermat divisor
  `2 ^ (2 ^ a.factorization 2) + 1 ∣ n / 2 ^ a`.
- `H3`: uniform bound `padicValNat 2 n ≤ A₂` carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2

/-- Exact two-adic valuation balance over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Valuations at `z` (`z % 24 = 17`) and `3` (`e_3 = 1`), and odd-part divisibility by the
strict Fermat factor `2 ^ (2 ^ a.factorization 2) + 1`. -/
def H2 : Prop :=
  ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    z % 24 = 17 → 2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (1 + z ^ n.factorization z).factorization 2 = 1 ∧
    (1 + 3 ^ n.factorization 3).factorization 2 = 2 ∧
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n

/-- Uniform bound on `padicValNat 2 n` in the composite odd-cofactor branch equipped with exact
2-adic valuation balance and strict Fermat odd-part divisibility. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z) ∧ (1 + z ^ n.factorization z).factorization 2 = 1) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hS128 hSprod ha4 h4a hu3 huodd h3 hferm hz => ?_⟩
  obtain ⟨hsum2, _⟩ := h1 n hn ha4
  obtain ⟨z, hzS, hzpr, hz137, hz24, hzdvd, hzev⟩ := hz
  obtain ⟨hzv2, _, hferm_odd⟩ := h2 n z hn ha4 h3 hz24 hferm
  exact hA₂ n hn hnsq S hS hS128 hSprod ha4 h4a hu3 huodd h3 hferm hferm_odd hsum2
    ⟨z, hzS, hzpr, hz137, hz24, hzdvd, hzev, hzv2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2
