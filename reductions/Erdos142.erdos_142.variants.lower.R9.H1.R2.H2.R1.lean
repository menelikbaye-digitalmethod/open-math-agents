import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1

open Erdos142 Filter

/-- Averaging translates of an extremizer against harmonic weights on the
upper logarithmic half of the interval gives a free set of large weight.
Ordinary shifts suffice: there are at most twice the interval length many
relevant shifts, and each point of the window receives one hit per element. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ j : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc (2 ^ (j / 2)) (2 ^ j) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧
      (j : ℝ) * ((r k (2 ^ j) : ℝ) / 2 ^ j) ≤
        10 * ∑ n ∈ A, (n : ℝ)⁻¹

/-- Uniform decay of the harmonic mass of progression-free sets on
windows from the square-root scale to the endpoint. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc (2 ^ (j / 2)) (2 ^ j) →
      (A : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ A, (n : ℝ)⁻¹ ≤ δ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2.H2 := by
  intro havg hmass k hk ε hε
  filter_upwards [havg k hk, hmass k hk (ε / 10) (by positivity),
    eventually_gt_atTop (0 : ℕ)] with j hj hm hpos
  obtain ⟨A, hA, hfree, hweight⟩ := hj
  have hbound := hm A hA hfree
  apply le_trans (sub_le_self _ (by positivity))
  apply (le_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < j)).2
  rw [mul_comm]
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1
