import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2_H2_R1

open Erdos142 Filter Finset
open scoped Topology

/-- Transfer an extremizer to a half interval in a cyclic group. -/
def H1 : Prop :=
  ∀ k i : ℕ, 5 ≤ k → ∃ A : Finset (ZMod (2 * 2 ^ i)),
    (A : Set (ZMod (2 * 2 ^ i))).IsAPOfLengthFree k ∧ r k (2 ^ i) ≤ A.card

/-- At any fixed positive multiple of reciprocal logarithmic density,
every sufficiently large dyadic cyclic group forces a progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k % 2 = 1 → ∀ c : ℝ, 0 < c →
    ∀ᶠ i : ℕ in atTop, ∀ A : Finset (ZMod (2 * 2 ^ i)),
      c * (2 * (2 : ℝ) ^ i) < ((i : ℝ) + 1) * A.card →
      ¬ (A : Set (ZMod (2 * 2 ^ i))).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2.H2 := by
  intro embed force k hk ho
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (force k hk ho (ε / 8) (by positivity))
  filter_upwards [eventually_ge_atTop (2 * N)] with j hj
  let s := Icc (j / 2) j
  have hc : (s.card : ℝ) ≤ (j : ℝ) + 1 := by
    exact_mod_cast (show s.card ≤ j + 1 by dsimp [s]; rw [Nat.card_Icc]; omega)
  have hpos : 0 < (j : ℝ) + 1 := by positivity
  have hterm (i : ℕ) (hi : i ∈ s) :
      (r k (2 ^ i) : ℝ) / 2 ^ i ≤ (ε / 2) / (j + 1) := by
    obtain ⟨hl, _⟩ := mem_Icc.mp hi
    obtain ⟨A, hf, ha⟩ := embed k i hk
    have hb := le_of_not_gt (fun h => hN i (by omega) A h hf)
    have hscale : (j : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by
      exact_mod_cast (show j + 1 ≤ 2 * (i + 1) by omega)
    have hcard : (r k (2 ^ i) : ℝ) ≤ A.card := by exact_mod_cast ha
    have hp : (0 : ℝ) < 2 ^ i := by positivity
    rw [div_le_div_iff₀ hp hpos]
    calc
      _ ≤ (A.card : ℝ) * (2 * ((i : ℝ) + 1)) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hε hp]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ∑ i ∈ s, (ε / 2) / (j + 1) := sum_le_sum hterm
    _ = (s.card : ℝ) * ((ε / 2) / (j + 1)) := by simp
    _ ≤ ((j : ℝ) + 1) * ((ε / 2) / (j + 1)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2_H2_R1
