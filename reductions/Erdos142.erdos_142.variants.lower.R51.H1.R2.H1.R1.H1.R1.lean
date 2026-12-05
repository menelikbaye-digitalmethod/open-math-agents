import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R1

open Filter Real

/-- Stretched exponential density decay for progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
      (A.card : ℝ) ≤ N * exp (-c * (log (N : ℝ)) ^ ε)

/-- Stretched exponential decay dominates every inverse polynomial. -/
def H2 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ m : ℕ,
    ∀ᶠ x : ℝ in atTop, exp (-c * x ^ ε) * x ^ m ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1.H1 := by
  intro hfree hdecay k hk
  obtain ⟨c, hc, ε, hε, hbound⟩ := hfree k hk
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hlog.eventually (hdecay c ε hc hε 5),
    hlog.eventually (eventually_ge_atTop (0 : ℝ))] with N hsize hsmall hpos
  change 0 ≤ log (N : ℝ) at hpos
  change exp (-c * log (N : ℝ) ^ ε) * log (N : ℝ) ^ 5 ≤ 1 at hsmall
  intro A hA hdense
  by_contra habs
  push_neg at habs
  have h := mul_le_mul_of_nonneg_right (hsize A hA habs) (pow_nonneg hpos 5)
  rw [mul_assoc] at h
  have hfinal := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ N by positivity)
  rw [mul_one] at hfinal
  exact hdense.not_ge (h.trans hfinal)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R1
