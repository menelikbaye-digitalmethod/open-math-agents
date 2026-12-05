import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1

/-!
# Reduction of `Erdos1052.erdos_1052.R5.H2.R3.H3.R1.H2`

Splits the non-Mersenne odd-exponent case (`3 ≤ v_q(n)`, `Odd (v_q(n))`) into:
- `H1`: the cubic case `n.factorization q = 3`;
- `H2`: the higher odd-power case `5 ≤ n.factorization q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1

def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → n.factorization q = 3 →
      1 < ordCompl[2] (1 + q) →
      (1 + q).factorization 2 ≤ padicValNat 2 n + 1 →
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ r < q ∧ 2 * r ∣ 1 + q) →
      (1 + q) * ((1 + q ^ 3) / (1 + q)) = 1 + q ^ 3 →
      Odd ((1 + q ^ 3) / (1 + q)) →
      q ^ 2 - q + 1 ≤ (1 + q ^ 3) / (1 + q) →
      ordCompl[2] (1 + q) * ((1 + q ^ 3) / (1 + q)) ∣ n →
      (1 + q ^ 3) / (1 + q) ∣ n →
      Nat.Coprime ((1 + q ^ 3) / (1 + q)) q →
      q ≤ 2 * padicValNat 2 n

def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 5 ≤ n.factorization q → Odd (n.factorization q) →
      1 < ordCompl[2] (1 + q) →
      (1 + q).factorization 2 ≤ padicValNat 2 n + 1 →
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ r < q ∧ 2 * r ∣ 1 + q) →
      (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) = 1 + q ^ n.factorization q →
      Odd ((1 + q ^ n.factorization q) / (1 + q)) →
      q ^ 2 - q + 1 ≤ (1 + q ^ n.factorization q) / (1 + q) →
      ordCompl[2] (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) ∣ n →
      (1 + q ^ n.factorization q) / (1 + q) ∣ n →
      Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q →
      q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, fun n hup hA h2p hcard q hqp hq5 hqn hfq3 hodd hord hkle hr hmul hcodd hlb hprod hdvd hcop => ?_⟩
  rcases hodd with ⟨m, hm⟩
  by_cases hm1 : m = 1
  · have hfq : n.factorization q = 3 := by omega
    rw [hfq] at hmul hcodd hlb hprod hdvd hcop
    exact h₁ n hup (lt_of_le_of_lt (le_max_left _ _) hA) h2p hcard q hqp hq5 hqn hfq hord hkle hr hmul hcodd hlb hprod hdvd hcop
  · have hfq5 : 5 ≤ n.factorization q := by omega
    exact h₂ n hup (lt_of_le_of_lt (le_max_right _ _) hA) h2p hcard q hqp hq5 hqn hfq5 ⟨m, hm⟩ hord hkle hr hmul hcodd hlb hprod hdvd hcop

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1
