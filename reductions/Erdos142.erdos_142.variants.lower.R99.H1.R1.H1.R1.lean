import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1

open Filter Real

/-- Dyadic summation of a quasipolynomial density saving bounds this moment. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∃ C : ℝ, ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ A, log (n : ℝ) ^ 3 / n ≤ C

/-- Average the weight captured by the integer representatives of cyclic translates.
An integer progression among representatives gives a cyclic progression. -/
def H2 : Prop :=
  ∀ (k p : ℕ), 3 ≤ k → p.Prime → ∀ B : Finset (ZMod p),
    (B : Set (ZMod p)).IsAPOfLengthFree k → ∀ w : ℕ → ℝ,
    ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
      (B.card : ℝ) * (∑ n ∈ Finset.Icc 1 p, w n) ≤ (p : ℝ) * ∑ n ∈ A, w n

/-- The cubic logarithmic harmonic sum grows on the order of the fourth power. -/
def H3 : Prop :=
  ∀ C : ℝ, ∀ᶠ p : ℕ in atTop,
    C * log (p : ℝ) ^ 3 ≤ ∑ n ∈ Finset.Icc 1 p, log (n : ℝ) ^ 3 / n

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1.H1 := by
  intro hmoment havg hsum k hk hmod
  obtain ⟨C, hC⟩ := hmoment k hk hmod
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hsum D, eventually_gt_atTop (1 : ℕ)] with p hmass hp
  intro hprime B hfree
  obtain ⟨A, hA, hweight⟩ := havg k p hk hprime B hfree (fun n ↦ log (n : ℝ) ^ 3 / n)
  have hlog := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp)
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_right _ hD
  calc
    (B.card : ℝ) * log (p : ℝ) ^ 3 * D = B.card * (D * log (p : ℝ) ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := hweight
    _ ≤ (p : ℝ) * D := mul_le_mul_of_nonneg_left ((hC A hA).trans (le_max_left _ _)) (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1
