import OMAReductions.R_Erdos564_erdos_564_R1

-- Reduction Erdos564.erdos_564.R1.H1.R1 of step Erdos564.erdos_564.R1.H1
-- Credit: @Oceanswave

/-!
# Four-Color Stepping-Up Tower Reduction for 3-Color 3-Uniform Ramsey Numbers (`R1.H1.R1`)

Reduces `OMA.R_Erdos564_erdos_564_R1.H1` (double-exponential lower bound for 3-color 3-uniform
hypergraph Ramsey numbers) into:
1. `H1`: The classical Erdős–Hajnal 4-color 3-uniform Ramsey tower lower bound
   `R_3(k; 4) ≥ 2 ^ (2 ^ (a * k))`, provable unconditionally by Erdős's 1947 random 2-coloring
   combined with the 4-color lexicographic stepping-up lemma.
2. `H2`: The open 3-color to 4-color linear clique-size comparison: adding a 4th color to a
   3-color forcing threshold preserves a constant fraction `d * k` of the monochromatic clique size.
-/

namespace OMA.R_Erdos564_erdos_564_R1_H1_R1

open Filter

/-- Classical Erdős–Hajnal four-color three-uniform Ramsey double-exponential lower bound. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 4, ∃ S : Finset (Fin m), S.card = k ∧
      ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    (2 : ℝ) ^ (2 : ℝ) ^ (a * k) ≤ m

/-- Linear clique-size transfer from three-color to four-color three-uniform Ramsey thresholds. -/
def H2 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 3, ∃ S : Finset (Fin m), S.card = k ∧
      ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ r : ℕ, d * k ≤ r ∧
      ∀ g : Finset (Fin m) → Fin 4, ∃ S : Finset (Fin m), S.card = r ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → g e = b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1.H1 := by
  rintro ⟨a, ha, hfour⟩ ⟨d, hd, htransfer⟩
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 hfour
  obtain ⟨N, hN⟩ := exists_nat_gt ((k₀ : ℝ) / d)
  refine ⟨a * d, mul_pos ha hd, ?_⟩
  filter_upwards [htransfer, eventually_ge_atTop N] with k hk hNk m h3
  obtain ⟨r, hr_ge, h4⟩ := hk m h3
  have hr_large : (k₀ : ℝ) ≤ (r : ℝ) := calc
    (k₀ : ℝ) ≤ (N : ℝ) * d := ((div_lt_iff₀ hd).mp hN).le
    _ ≤ (k : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hNk) hd.le
    _ = d * k := mul_comm _ _
    _ ≤ r := hr_ge
  have hexp : (a * d) * k ≤ a * r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hr_ge ha.le
  exact le_trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp))
    (hk₀ r (by exact_mod_cast hr_large) m h4)

end OMA.R_Erdos564_erdos_564_R1_H1_R1
