import OMAStatements.S_mo_194436
import Mathlib
open OMA.S_mo_194436 Filter MeasureTheory
private theorem vanish {d : ℕ} (hd : d ≠ 0) (A : Finset (Space d)) : densities A = (0,0) := by
  classical
  have hb (r : ℝ) (x : Space d) : count A r x ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have lim (f : ℝ → ℕ) (hf : ∀ r, f r ≤ A.card) : Tendsto (fun r : ℝ => (f r : ℝ) / r^d) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hd) : Tendsto (fun r : ℝ => (A.card : ℝ) / r^d) atTop (nhds 0))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact div_le_div_of_nonneg_right (by exact_mod_cast hf r) (pow_nonneg hr _)
  apply Prod.ext
  · apply Tendsto.limsup_eq
    apply lim
    intro r
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact hb r x
  · apply Tendsto.liminf_eq
    apply lim
    intro r
    exact le_trans (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self (0 : Space d))) (hb r 0)
theorem OMA.solution : type_of% @OMA.S_mo_194436.main := by
  classical
  intro d n hd Ω _ μ _ X E
  simp only [vanish hd]
  split_ifs with h <;> simp [h]
