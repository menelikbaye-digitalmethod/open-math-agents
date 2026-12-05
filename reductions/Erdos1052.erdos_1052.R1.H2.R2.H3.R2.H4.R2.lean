import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

/-!
# Subbarao-Warren (1966) / Wall (1975) structural decomposition for Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4

We decompose `Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4` into three classical Subbarao-Warren / Wall theorems and a
strictly narrowed core:
- `H1`: For every unitary perfect number `n`, `5 ≤ n.primeFactors.card ↔ 4 ≤ padicValNat 2 n`
  and `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
- `H2`: For every unitary perfect number `n`, `padicValNat 2 n ≠ 4` and `padicValNat 2 n ≠ 5`.
- `H3`: For every unitary perfect number `n` with `4 ≤ padicValNat 2 n` and `¬ 3 ∣ n`,
  `12 ≤ padicValNat 2 n`, `Even (padicValNat 2 n)`, and `12 ≤ (n.primeFactors.erase 2).card`.
- `H4`: The core statement equipped with all three structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2_H4_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (5 ≤ n.primeFactors.card ↔ 4 ≤ padicValNat 2 n) ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n ≠ 4 ∧ padicValNat 2 n ≠ 5

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → ¬ 3 ∣ n →
    12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    (5 ≤ n.primeFactors.card → 6 ≤ padicValNat 2 n) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (5 ≤ n.primeFactors.card → ¬ 3 ∣ n →
      12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card) →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4 := by
  rintro h1 h2 h3 ⟨B, h4⟩
  refine ⟨B, fun n hn => ?_⟩
  obtain ⟨hiff, hdvd⟩ := h1 n hn
  obtain ⟨hne4, hne5⟩ := h2 n hn
  exact h4 n hn (fun h5 => by have := hiff.mp h5; omega) hdvd
    (fun h5 hndvd3 => h3 n hn (hiff.mp h5) hndvd3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2_H4_R2
