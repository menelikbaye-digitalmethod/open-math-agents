import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1

/-- Stretched-exponential density decay on initial intervals of dyadic size. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    ∃ C c ε : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (j : ℕ) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (j + 1)) →
        (A : Set ℕ).IsAPOfLengthFree k →
        (A.card : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)

/-- Every positive stretched-exponential rate absorbs a cubic weight. -/
def H2 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x →
    Real.exp (-c * x ^ ε) * (x + 1) ^ 3 ≤ M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1.H1 := by
  intro hd hw k hk ho
  obtain ⟨C, c, ε, hC, hc, he, h⟩ := hd k hk ho
  obtain ⟨M, hM, hm⟩ := hw c ε hc he
  refine ⟨C * M, mul_nonneg hC hM, ?_⟩
  intro B hB j
  let A := B.filter fun n => Nat.log 2 n = j
  have hr : A ⊆ Finset.range (2 ^ (j + 1)) := by
    intro n hn
    obtain ⟨_, hj⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_range.mpr (by simpa [hj] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hf : (A : Set ℕ).IsAPOfLengthFree k := by
    intro T hT
    exact hB T (fun n hn => (Finset.mem_filter.mp (hT hn)).1)
  calc
    (A.card : ℝ) * ((j : ℝ) + 1) ^ 3 ≤ _ :=
      mul_le_mul_of_nonneg_right (h j A hr hf) (by positivity)
    _ = (C * (2 : ℝ) ^ j) * (Real.exp (-c * (j : ℝ) ^ ε) * ((j : ℝ) + 1) ^ 3) := by ring
    _ ≤ (C * (2 : ℝ) ^ j) * M := mul_le_mul_of_nonneg_left (hm j (by positivity)) (by positivity)
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1
