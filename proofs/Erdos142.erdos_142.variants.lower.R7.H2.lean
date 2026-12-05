import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7

/-! Apply the existing two-point progression theorem directly to each candidate
for the supremum, then compare the constant bound with the logarithm. -/

open Erdos142 Filter Asymptotics Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7.H2 := by
  have bound (N : ℕ) : r 2 N ≤ 1 := by
    apply csSup_le'
    rintro _ ⟨A, _, free, rfl⟩
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have impossible {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (near : u < v) : False :=
      (by decide : ¬ (2 : ℕ∞) ≤ 1)
        (free _ (Set.pair_subset hu hv) (Nat.isAPOfLength_pair near))
    exact le_antisymm (le_of_not_gt (impossible hy hx)) (le_of_not_gt (impossible hx hy))
  show (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log (N : ℝ))
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound hc,
    eventually_ge_atTop 3] with N small hN
  have lpos : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have np : (0 : ℝ) ≤ N := by positivity
  have hsmall : log (N : ℝ) ≤ c * (N : ℝ) := by
    simpa [Function.comp_apply, Real.norm_of_nonneg lpos.le, Real.norm_of_nonneg np] using small
  have hbound : (r 2 N : ℝ) ≤ 1 := by exact_mod_cast bound N
  have hlarge : 1 ≤ c * ((N : ℝ) / log (N : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ lpos, one_mul]
    exact hsmall
  change ‖(r 2 N : ℝ)‖ ≤ c * ‖(N : ℝ) / log (N : ℝ)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (div_nonneg np lpos.le)]
  exact hbound.trans hlarge
