import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1

/-- A finite set contains every repeated odd prime in this family. -/
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 → p ∈ S

/-- For each fixed repeated odd prime, one modulus excludes all incoming factors. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ e : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, ¬ p ^ e ∣ 1 + q ^ n.factorization q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2.H1 := by
  rintro ⟨S, hS⟩ h
  choose e he using h
  refine ⟨S.sup (fun p => p ^ e p), ?_⟩
  intro n hn hf p hp ho hr q hq k hd
  have hk : k < e p := by
    by_contra! hle
    exact he p n hn hf hp ho hr q hq ((pow_dvd_pow p hle).trans hd)
  exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos hk.le).trans
    (Finset.le_sup (f := fun p => p ^ e p) (hS n hn hf p hp ho hr))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1
