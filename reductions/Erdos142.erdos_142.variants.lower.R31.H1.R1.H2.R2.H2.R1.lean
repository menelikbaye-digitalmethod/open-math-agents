import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H2_R1

open Filter

/-- Quasipolynomial interval bound at density parameter two to the minus t. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ᶠ t : ℕ in atTop,
    ∀ N : ℕ, 2 ^ (t ^ C) ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
      A.card * 2 ^ t ≤ N

/-- Every large dyadic exponent admits a density parameter above the
fourth-power threshold and below the prescribed polynomial scale. -/
def H2 : Prop :=
  ∀ C T : ℕ, ∀ᶠ j : ℕ in atTop,
    ∃ t : ℕ, T ≤ t ∧ t ^ C ≤ j ∧ j ^ 4 < 2 ^ t

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2.H2 := by
  intro bound scales k hk
  obtain ⟨C, hC⟩ := bound k hk
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  filter_upwards [scales C T] with j hj
  obtain ⟨t, ht, hp, he⟩ := hj
  intro A hA hd
  by_contra! hfree
  have upper := hT t ht (2 ^ j) (Nat.pow_le_pow_right (by decide) hp) A hA hfree
  have hpos : 0 < A.card := by
    by_contra! hz
    have := Nat.eq_zero_of_le_zero hz
    simp [this] at hd
  exact (not_lt_of_ge (le_trans upper hd)) (Nat.mul_lt_mul_of_pos_left he hpos)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H2_R1
