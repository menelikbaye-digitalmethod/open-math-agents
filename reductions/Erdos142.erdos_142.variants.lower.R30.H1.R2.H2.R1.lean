import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1

open Filter Real

/-- Pigeonholing the colors gives a fiber whose density times the fourth
power of the logarithm eventually exceeds any fixed threshold. -/
def H1 : Prop :=
  ∀ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ c : ℕ → ℤ,
    (((Finset.Icc 1 N).image c).card : ℝ) ≤ 4 * log (N : ℝ) ^ 3 →
    ∃ z : ℤ, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (∀ x ∈ A, c x = z) ∧
      C ≤ (A.card : ℝ) / N * log (N : ℝ) ^ 4

/-- Quantitative density increment on an affine subprogression for sets
avoiding a fixed progression length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∃ C : ℝ, ∀ N : ℕ, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → C ≤ (A.card : ℝ) / N * log (N : ℝ) ^ 4 →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
    ∃ M b s : ℕ, ∃ B : Finset ℕ, M < N ∧ 0 < s ∧ B ⊆ Finset.Icc 1 M ∧
      (∀ x ∈ B, b + x * s ∈ A) ∧
      16 * ((A.card : ℝ) / N) ≤ (B.card : ℝ) / M ∧ log (N : ℝ) ≤ 2 * log (M : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2.H2 := by
  intro hseed hinc k hk hmod
  obtain ⟨C, inc⟩ := hinc k hk hmod
  have descend (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
      (hw : C ≤ (A.card : ℝ) / N * log (N : ℝ) ^ 4) :
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
    induction N using Nat.strong_induction_on generalizing A with
    | h N ih =>
      by_contra hfree
      obtain ⟨M, b, s, B, hM, hs, hB, embed, hdens, hlog⟩ := inc N A hA hw hfree
      have hn : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      have hp := pow_le_pow_left₀ hn hlog 4
      have hwB : C ≤ (B.card : ℝ) / M * log (M : ℝ) ^ 4 := calc
        C ≤ _ := hw
        _ ≤ (A.card : ℝ) / N * (2 * log (M : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (16 * ((A.card : ℝ) / N)) * log (M : ℝ) ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdens (by positivity)
      obtain ⟨a, d, hd, h⟩ := ih M hM B hB hwB
      apply hfree
      refine ⟨b + a * s, d * s, Nat.mul_pos hd hs, ?_⟩
      intro i hi
      simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using embed _ (h i hi)
  filter_upwards [hseed C] with N seed
  intro c hc
  obtain ⟨z, A, hA, hz, hw⟩ := seed c hc
  obtain ⟨a, d, hd, h⟩ := descend N A hA hw
  have ha : a ∈ A := by simpa using h 0 (by omega)
  exact ⟨a, d, hd, fun i hi => ⟨hA (h i hi), (hz _ (h i hi)).trans (hz _ ha).symm⟩⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1
