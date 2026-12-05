import OMAReductions.R_Erdos14_erdos_14_parts_ii_R1

/-! Proof of H1. -/

open Asymptotics Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos14_erdos_14_parts_ii_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_ge (max (1 / ε) 1)
  have hm1 : 1 ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨N₀, hN₀⟩ := hA m hm1
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  have hcount : Erdos14.nonUniqueSumCount A N =
      (((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card : ℝ) := by
    unfold Erdos14.nonUniqueSumCount
    congr 1
    have hset : (Set.Icc 1 N \ allUniqueSums A) =
        (((Finset.Icc 1 N).filter (fun n =>
          ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
            ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a)) : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_sdiff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        allUniqueSums, Set.mem_ofPred_eq, Prod.exists]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun hex => h2 ?_⟩
      · rcases hex with ⟨a, ha, b, hb, hab, hu⟩; exact ⟨a, b, ha, hb, hab, hu⟩
      · rcases hex with ⟨a, b, ha, hb, hab, hu⟩; exact ⟨a, ha, b, hb, hab, hu⟩
    rw [hset, Set.ncard_coe_finset]
  rw [hcount]
  set U := ((Finset.Icc 1 N).filter (fun n =>
    ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
      ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card
  have hnat := hN₀ N hN
  have hsq_r : ((m : ℝ) * (U : ℝ)) ^ 2 ≤ (N : ℝ) := by
    have : ((m ^ 2 * U ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  have hle_sqrt : (m : ℝ) * (U : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) * (U : ℝ))]
    exact Real.sqrt_le_sqrt hsq_r
  have h1m : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have := (div_le_iff₀ hε).mp (le_trans (le_max_left _ _) hm)
    linarith
  unfold Erdos14.squareRoot
  rw [Real.norm_of_nonneg (Nat.cast_nonneg U), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hdiv : (U : ℝ) ≤ (1 / (m : ℝ)) * Real.sqrt (N : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos]
    linarith
  exact le_trans hdiv (mul_le_mul_of_nonneg_right h1m (Real.sqrt_nonneg _))
