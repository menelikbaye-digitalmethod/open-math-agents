import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H2_R2

/-- The repeated odd prime divisors lie in a bounded range. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → q ≤ Q

/-- At each fixed odd prime the valuations are bounded across unitary perfect numbers. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ e : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization q ≤ e

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3.H2 := by
  rintro ⟨Q, hQ⟩ he
  classical
  let bound (q : ℕ) : ℕ :=
    if h : q.Prime ∧ q ≠ 2 then (he q h.1 h.2).choose else 0
  refine ⟨∑ q ∈ Finset.range (Q + 1), (1 + q ^ bound q), ?_⟩
  intro n hn _ p _ _ _ q hq hodd hrep hdiv
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hexp : n.factorization q ≤ bound q := by
    simpa [bound, hprime, hodd] using (he q hprime hodd).choose_spec n hn
  have hmem : q ∈ Finset.range (Q + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hQ n hn q hq hodd hrep))
  calc
    p ≤ 1 + q ^ n.factorization q := Nat.le_of_dvd (by omega) hdiv
    _ ≤ 1 + q ^ bound q := Nat.add_le_add_left (Nat.pow_le_pow_right hprime.pos hexp) 1
    _ ≤ _ := Finset.single_le_sum (f := fun r => 1 + r ^ bound r)
      (fun r _ => Nat.zero_le _) hmem

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H2_R2
