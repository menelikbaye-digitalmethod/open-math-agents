import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2

/-! A stretched-exponential density bound rules out the sparse budget premise. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1

/-- The fixed-length stretched-exponential density estimate of
OpenAI, Quasipolynomial Bounds for Arithmetic Progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ A * N * Real.exp (-c * (Real.log N) ^ ε)

/-- A stretched-exponential upper envelope forces the square root of the
logarithmic inverse density to dominate the iterated logarithm. -/
def H2 : Prop :=
  ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ B : ℝ,
    ∀ x y : ℝ, 2 ≤ x → 0 < y →
      y ≤ A * x * Real.exp (-c * (Real.log x) ^ ε) →
      Real.log (Real.log x) < (max 2 (Real.log (2 * x / y))) ^ (1 / 2 : ℝ) + B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2.H1 := by
  intro hdensity henvelope k hk _
  obtain ⟨A, c, ε, hA, hc, hε, hbound⟩ := hdensity k hk
  obtain ⟨B, hB⟩ := henvelope A c ε hA hc hε
  refine ⟨1 / 2, 1, 2, B, by norm_num, by norm_num, zero_lt_one, ?_⟩
  intro R hR N S hN hS hpos hfree
  dsimp only
  intro _ hbudget
  have hlt := hB N S.card (by exact_mod_cast hN) (by exact_mod_cast hpos)
    (hbound N S hN hS hfree)
  rw [one_mul] at hbudget
  exfalso
  linarith only [hlt, hbudget, hR]

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1
