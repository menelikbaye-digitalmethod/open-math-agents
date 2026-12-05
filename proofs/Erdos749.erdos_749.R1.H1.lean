import OMAReductions.R_Erdos749_erdos_749_R1

-- Credit: @Oceanswave
/-! Rational-grid and uniform finite-window bridge (`Erdos749.erdos_749.R1.H1`). -/

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1.H1 := by
  intro h2 ε hε
  let k : ℕ := ⌈1 / ε⌉₊ + 1
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1k_le : 1 / (k : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / ε⌉₊ ≤ k by omega))
    rw [div_le_iff₀ hkpos]
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  obtain ⟨A, C, N0, hC, hN0⟩ := h2 k hk1
  refine ⟨A, ?_, ?_⟩
  · unfold Set.lowerDensity
    have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop
        (fun b : ℕ => (A + A).partialDensity Set.univ b) :=
      ⟨1, fun a ha => by
        rcases (eventually_map.mp ha).exists with ⟨b, hb⟩
        exact le_trans hb (Set.partialDensity_le_one (A + A) Set.univ b)⟩
    have hbound : 1 - 1 / (k : ℝ) ≤
        Filter.liminf (fun b : ℕ => (A + A).partialDensity Set.univ b) atTop := by
      refine Filter.le_liminf_of_le hcob ?_
      filter_upwards [eventually_ge_atTop (max N0 1)] with b hb
      have hbN0 : N0 ≤ b := le_trans (le_max_left N0 1) hb
      have hb1 : 1 ≤ b := le_trans (le_max_right N0 1) hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      unfold Set.partialDensity
      have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
        rw [Set.univ_inter]
        have heq : Set.Iio b = (Finset.range b : Set ℕ) := by ext x; simp
        rw [heq, Set.ncard_coe_finset, Finset.card_range]
      have hnum : (((A + A) ∩ Set.univ) ∩ Set.Iio b).ncard =
          ((Finset.range b).filter (fun n => n ∈ A + A)).card := by
        rw [Set.inter_univ, ← Set.ncard_coe_finset]
        congr 1; ext x
        simp [and_comm]
      rw [hden, hnum, le_div_iff₀ hbpos]
      exact hN0 b hbN0
    linarith
  · refine IsBigO.of_bound (C : ℝ) (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_one, mul_one]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sumRep A n))]
    exact_mod_cast hC n
