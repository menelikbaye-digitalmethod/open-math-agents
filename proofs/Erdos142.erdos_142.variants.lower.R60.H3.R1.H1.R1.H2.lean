import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1
import Mathlib

/-!
# A polynomial is eventually below 2^m

Step H2 of reduction R60.H3.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for every C there is
m₀ with (3m + C)^C ≤ 2^m for all m ≥ m₀. Elementary.

Proof. m^C / 2^m tends to 0 (Mathlib's tendsto_pow_const_div_const_pow_of_one_lt), so eventually
(a + b + 1)^C m^C ≤ 2^m, and a m + b ≤ (a + b + 1) m for m ≥ 1 (lemma gen); the step is the case a
= 3, b = C.
-/

/-- A polynomial in `m` is eventually at most `2 ^ m`. -/
theorem OMAGen.gen (a b C : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, (a * m + b) ^ C ≤ 2 ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((a : ℝ) + b + 1) ^ C := by positivity
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hpos))
  refine ⟨max m₁ 1, fun m hm => ?_⟩
  have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have h2 : (a * m + b) ^ C ≤ ((a + b + 1) * m) ^ C := Nat.pow_le_pow_left (by nlinarith) C
  have h3 : ((((a : ℝ) + b + 1) * m) ^ C : ℝ) ≤ 2 ^ m := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    rw [mul_pow]
    linarith
  exact h2.trans (by exact_mod_cast h3)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1.H2 := by
  intro C
  obtain ⟨m₀, hm₀⟩ := OMAGen.gen 3 C C
  exact ⟨m₀, hm₀⟩
