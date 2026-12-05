import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1

/-- Quantitative interval threshold at reciprocal density x, with the polynomial
cost of counting embeddings absorbed into the exponential. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ x : ℝ, 2 ≤ x → ∃ M : ℕ, 0 < M ∧
      2 * x * (M : ℝ) ^ 2 ≤ Real.exp (C * Real.log x ^ B) ∧
      ∀ A : Finset ℕ, A ⊆ Finset.range M → (M : ℝ) ≤ x * A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, a + i * d ∈ A

/-- Average over affine copies of an interval at half the ambient density.
A fixed progression has at most M squared choices of its starting index and
index difference. When the modulus is smaller than M the diagonal suffices. -/
def H2 : Prop :=
  ∀ (k M : ℕ) (x : ℝ), 5 ≤ k → 0 < M → 2 ≤ x →
    (∀ A : Finset ℕ, A ⊆ Finset.range M → (M : ℝ) ≤ x * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, a + i * d ∈ A) →
    ∀ (p : ℕ) [Fact p.Prime] (T : Finset (ZMod p)), 2 * (p : ℝ) ≤ x * T.card →
      (p : ℝ) ^ 2 ≤ (2 * x * (M : ℝ) ^ 2) *
        (((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2.H1 := by
  intro hthreshold hcount k hk
  obtain ⟨C, B, hC, hB, hscale⟩ := hthreshold k hk
  refine ⟨C, B, hC, hB, ?_⟩
  intro p hp T hT
  have ht : (0 : ℝ) < T.card := by exact_mod_cast hT
  have hcard : T.card ≤ p := by simpa using T.card_le_univ
  have hx : 2 ≤ 2 * (p : ℝ) / T.card := by
    apply (le_div_iff₀ ht).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)
  obtain ⟨M, hM, hcost, hlocal⟩ := hscale _ hx
  apply (hcount k M _ hk hM hx hlocal p T (by rw [div_mul_cancel₀ _ ht.ne'])).trans
  exact mul_le_mul_of_nonneg_right hcost (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1
