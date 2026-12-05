import OMAReductions.R_Erdos264_erdos_264_parts_ii_R1

-- Credit: @Oceanswave
/-! Summability and rational prefix-splitting bridge (`Erdos264.erdos_264.parts.ii.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos264_erdos_264_parts_ii_R1.H1 := by
  intro h2 b hbddAbove hbddBelow hnonzero hb_ne
  obtain ⟨U, hU⟩ := hbddAbove
  obtain ⟨L, hL⟩ := hbddBelow
  let B : ℕ := max 1 (max U.natAbs L.natAbs)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hb_abs : ∀ n : ℕ, |b n| ≤ (B : ℤ) := by
    intro n
    have hleU : b n ≤ U := hU ⟨n, rfl⟩
    have hgeL : L ≤ b n := hL ⟨n, rfl⟩
    have hU_le : U ≤ (B : ℤ) := by
      have h1 : (U.natAbs : ℤ) ≤ (B : ℤ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
      have h2' : U ≤ (U.natAbs : ℤ) := Int.le_natAbs
      linarith
    have hL_ge : -(B : ℤ) ≤ L := by
      have h1 : (L.natAbs : ℤ) ≤ (B : ℤ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
      have h2' : -L ≤ (L.natAbs : ℤ) := by
        simpa [Int.natAbs_neg] using Int.le_natAbs (a := -L)
      linarith
    exact abs_le.mpr ⟨le_trans hL_ge hgeL, le_trans hleU hU_le⟩
  have hb_ne0 : ∀ n : ℕ, b n ≠ 0 := fun n h => hb_ne ⟨n, h⟩
  let N0 : ℕ := 2 * B + 2
  have hBN0 : B < N0.factorial := by
    have hself : N0 ≤ N0.factorial := Nat.self_le_factorial N0
    omega
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (((n.factorial : ℤ) + b n : ℤ) : ℝ)
  have hsumm : Summable f := by
    have hdom : Summable (fun n : ℕ => (2 : ℝ) / (n.factorial : ℝ)) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) ^ n / (n.factorial : ℝ)) :=
        Real.summable_pow_div_factorial 1
      have h2' : Summable (fun n : ℕ => (2 : ℝ) * ((1 : ℝ) ^ n / (n.factorial : ℝ))) :=
        h1.mul_left 2
      refine h2'.congr fun n => ?_
      simp only [one_pow]
      ring
    rw [← summable_nat_add_iff N0] at hdom ⊢
    refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ) / ((n + N0).factorial : ℝ)) hdom ?_
    intro n
    have hfac_ge : 2 * B < (n + N0).factorial := by
      have h1 : n + N0 ≤ (n + N0).factorial := Nat.self_le_factorial (n + N0)
      omega
    have hbn_le : -(B : ℤ) ≤ b (n + N0) := (abs_le.mp (hb_abs (n + N0))).1
    have hden_ge : (((n + N0).factorial : ℝ) / 2) ≤ ((((n + N0).factorial : ℤ) + b (n + N0) : ℤ) : ℝ) := by
      have hZ : (((n + N0).factorial : ℤ)) ≤ 2 * (((n + N0).factorial : ℤ) + b (n + N0)) := by
        omega
      have hR : (((n + N0).factorial : ℕ) : ℝ) ≤
          2 * ((((n + N0).factorial : ℤ) + b (n + N0) : ℤ) : ℝ) := by
        exact_mod_cast hZ
      linarith
    have hfac_pos : (0 : ℝ) < ((n + N0).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hden_pos : (0 : ℝ) < ((((n + N0).factorial : ℤ) + b (n + N0) : ℤ) : ℝ) := by linarith
    dsimp only [f]
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one hden_pos.le)]
    rw [div_le_div_iff₀ hden_pos hfac_pos]
    linarith
  have hsplit : (∑' n : ℕ, f n) = (∑ n ∈ Finset.range N0, f n) + ∑' n : ℕ, f (n + N0) :=
    (hsumm.sum_add_tsum_nat_add N0).symm
  have hprefix_rat : ∃ q : ℚ, (q : ℝ) = ∑ n ∈ Finset.range N0, f n := by
    refine ⟨∑ n ∈ Finset.range N0, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ), ?_⟩
    simp only [f]
    push_cast
    rfl
  obtain ⟨q, hq⟩ := hprefix_rat
  have htail_irr : Irrational (∑' n : ℕ, f (n + N0)) :=
    h2 B N0 (fun n => b (n + N0)) hB1 hBN0 (fun n => ⟨hb_ne0 (n + N0), hb_abs (n + N0)⟩)
  have hfull_irr : Irrational (∑' n : ℕ, f n) := by
    rw [hsplit, ← hq]
    exact htail_irr.ratCast_add q
  simpa [f] using hfull_irr
