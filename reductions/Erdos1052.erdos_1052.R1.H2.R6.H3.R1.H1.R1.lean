import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1

/-! Bound the q-free part by reconstructing it from its prime powers. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R1

-- Uniform smoothness of the q-free part.
def H1 : Prop :=
  ∃ P : ℕ, ∀ b q e n : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    ∀ p ∈ b.primeFactors, p ≤ P

-- Each fixed prime has bounded multiplicity, uniformly across the towers.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ E : ℕ, ∀ b q e n : ℕ, q ∈ (2 ^ b + 1).primeFactors →
    ¬ q ∣ b → Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    b.factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1.H1 := by
  classical
  rintro ⟨P, hP⟩ h₂
  let E (p : ℕ) := if hp : p.Prime then (h₂ p hp).choose else 0
  refine ⟨∏ p ∈ Finset.Icc 2 P, p ^ E p, ?_⟩
  intro b q e n hq hb hn ha
  have hsub : b.primeFactors ⊆ Finset.Icc 2 P := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      hP b q e n hq hb hn ha p hp⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero q)
  calc
    b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
      Nat.prod_primeFactors_pow_factorization hb0
    _ ≤ ∏ p ∈ b.primeFactors, p ^ E p := by
      apply Finset.prod_le_prod'
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      apply Nat.pow_le_pow_right hprime.pos
      simpa [E, hprime] using (h₂ p hprime).choose_spec b q e n hq hb hn ha
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
      Nat.one_le_pow _ _ (by have := (Finset.mem_Icc.mp hp).1; omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R1
