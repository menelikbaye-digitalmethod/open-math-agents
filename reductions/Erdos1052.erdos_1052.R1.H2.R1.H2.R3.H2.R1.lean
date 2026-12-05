import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

/-!
# Split unitary balance and repeated-prime cross-divisibility for R1.H2.R1.H2.R3.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2` (composite odd-cofactor exponent branch)
into three steps:
- `H1`: exact split unitary balance over `{2}`, repeated odd primes `S`, and simple odd primes `P`,
  together with `S.card + P.card ≤ padicValNat 2 n + 1`.
- `H2`: `2 ^ a + 1 ∣ n / 2 ^ a` and coprime cross-divisibility of every `q ^ e_q` (`q ∈ S`).
- `H3`: uniform bound `padicValNat 2 n ≤ A₂` carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1

/-- Exact split unitary balance and odd prime count bound over `S` (repeated) and `P` (simple). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) ∧
    S.card + P.card ≤ padicValNat 2 n + 1

/-- Odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` and coprime cross-divisibility of every
repeated odd prime power `q ^ e_q` (`q ∈ S`). -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))

/-- Uniform bound on `padicValNat 2 n` in the composite odd-cofactor branch with split balance
and cross-divisibility. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hS128 hSprod ha4 h4a hu3 huodd h3 hferm hz => ?_⟩
  obtain ⟨hbal, hcnt⟩ := h1 n hn ha4 S hS
  obtain ⟨hodd, hcross⟩ := h2 n hn ha4 S hS hbal
  exact hA₂ n hn hnsq S hS hS128 hSprod ha4 h4a hu3 huodd h3 hferm hz hcnt hodd hcross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1
