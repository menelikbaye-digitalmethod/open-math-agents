import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1

open Finset

/-- A summable density envelope for finite progression-free sets on dyadic intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ b : ℕ → ℝ, Summable b ∧
    ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Ico (2 ^ n) (2 ^ (n + 1)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ n * b n

/-- Dyadic comparison for the reciprocal series, with zero contributing zero. -/
def H2 : Prop :=
  ∀ (S : Set ℕ) [DecidablePred (· ∈ S)] (b : ℕ → ℝ), Summable b →
    (∀ n : ℕ, (((Ico (2 ^ n) (2 ^ (n + 1))).filter (· ∈ S)).card : ℝ) ≤
      (2 : ℝ) ^ n * b n) → Summable (fun x : S => (x.val : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2.H3 := by
  classical
  intro hfinite hsum S hdiv k hk
  by_contra hfree
  obtain ⟨b, hb, hbound⟩ := hfinite k hk
  apply hdiv
  apply hsum S b hb
  intro n
  apply hbound n _ (filter_subset _ _)
  rintro ⟨a, d, hd, hap⟩
  exact hfree ⟨a, d, hd, fun i hi => (mem_filter.mp (hap i hi)).2⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1
