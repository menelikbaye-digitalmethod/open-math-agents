import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3

/-!
# Exact 2-adic balance and half-order Fermat divisibility for R1.H2.R1.H1.R3.H1

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1` (seed-coupled non-admissible branch) into:
- `H1`: `1 ≤ padicValNat 2 n` and exact 2-adic valuation balance over `n.primeFactors.erase 2`.
- `H2`: for any odd prime `z` and half-order `d = orderOf (2 : ZMod z) / 2` with `Even (orderOf 2)`,
  `d ∣ a`, `Odd (a / d)`, we have `2 * d ∣ z - 1`, `2 * d + 1 ≤ z`, and `d.factorization 2 = a.factorization 2`.
- `H3`: uniform bound `padicValNat 2 n ≤ A₁` carrying these 2-adic and half-order invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2

/-- `1 ≤ a` and exact 2-adic valuation balance over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Half-order Fermat divisibility `2 * d ∣ z - 1`, linear lower bound `2 * d + 1 ≤ z`,
and 2-adic matching `d.factorization 2 = a.factorization 2`. -/
def H2 : Prop :=
  ∀ a z : ℕ, 1 ≤ a → z.Prime → z ≠ 2 →
    let d := orderOf (2 : ZMod z) / 2
    0 < d → Even (orderOf (2 : ZMod z)) → d ∣ a → Odd (a / d) →
    2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = a.factorization 2

/-- Uniform bound on `padicValNat 2 n` in the seed-coupled branch equipped with exact 2-adic
balance and half-order Fermat divisibility `2 * d ∣ z - 1`, `2 * d + 1 ≤ z`, `v_2(d) = v_2(a)`. -/
def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = (padicValNat 2 n).factorization 2) →
    padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA₁⟩ := h3
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed => ?_⟩
  obtain ⟨ha1, hsum2, _⟩ := h1 n hn
  obtain ⟨z, hzS, hzdvd, hd0, hord_ev, hda, hqodd⟩ := hseed
  obtain ⟨hzpr, hz2, _⟩ := (hS z).mp hzS
  obtain ⟨h2ddvd, h2dle, hv2eq⟩ := h2 (padicValNat 2 n) z ha1 hzpr hz2 hd0 hord_ev hda hqodd
  exact hA₁ n hn hnsq S hS hnot ⟨z, hzS, hzdvd, hd0, hord_ev, hda, hqodd⟩ ha1 hsum2
    ⟨z, hzS, hzdvd, h2ddvd, h2dle, hv2eq⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2
