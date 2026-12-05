import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1

/-! Bounds for the number and multiplicity of contributions to the valuation at three. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H1_R1

/-- Bound the number of prime powers supplying a factor of three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    (n.primeFactors.filter (fun p => 0 < (1 + p ^ n.factorization p).factorization 3)).card ≤ C

/-- Bound the multiplicity of three supplied by any single prime power. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1.H1 := by
  rintro ⟨C, hC⟩ ⟨M, hM⟩
  refine ⟨C * M, ?_⟩
  intro n hn hrep
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization 3
  let S := n.primeFactors.filter (fun p => 0 < v p)
  have he := congrArg (fun x : ℕ => x.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1.balance_eq hn)
  rw [Nat.factorization_prod_apply (g := fun p => 1 + p ^ n.factorization p)
    (fun p _ => by positivity), Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply] at he
  have hs : ∑ p ∈ S, v p = ∑ p ∈ n.primeFactors, v p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp h
    by_contra! hpos
    exact h (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  calc
    n.factorization 3 ≤ ∑ p ∈ n.primeFactors, v p := by
      unfold v
      omega
    _ = ∑ p ∈ S, v p := hs.symm
    _ ≤ ∑ _p ∈ S, M := Finset.sum_le_sum fun p hp =>
      hM n hn hrep p (Finset.mem_filter.mp hp).1
    _ = S.card * M := by simp
    _ ≤ C * M := Nat.mul_le_mul_right M (hC n hn hrep)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H1_R1
