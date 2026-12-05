import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1

/-!
Split the uniform seed–core GCD bound by the cardinality of the simple odd prime set `S`.
When `S.card = 4` the 2-adic budget is tightest; when `5 ≤ S.card` more simple shifts
contribute and the repeated core faces a weaker supply constraint.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R5

/-- Uniform `gcd(c, 2 ^ v_2(n) + 1)` bound at the threshold `S.card = 4`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    S.card = 4 → Nat.gcd c (2 ^ n.factorization 2 + 1) ≤ A₁

/-- Uniform `gcd(c, 2 ^ v_2(n) + 1)` bound when at least five simple odd primes contribute. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    5 ≤ S.card → Nat.gcd c (2 ^ n.factorization 2 + 1) ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, fun n hn hS4 => ?_⟩
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  by_cases hEq : S.card = 4
  · exact (hA₁ n hn (hSdef ▸ hEq)).trans (le_max_left _ _)
  · have h5 : 5 ≤ S.card := Nat.lt_of_le_of_ne hS4 (Ne.symm hEq)
    exact (hA₂ n hn (hSdef ▸ h5)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R5