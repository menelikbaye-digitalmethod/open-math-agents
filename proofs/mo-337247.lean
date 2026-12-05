import OMAStatements.S_mo_337247

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_337247.main := by
  intro X _ _ f
  let M : ℝ := ‖f‖
  have hM : ∀ x : X, |f x| ≤ M := fun x => by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hM_nonneg : 0 ≤ M := norm_nonneg f
  let g : ℕ → X → X → ℝ := fun k x y => f y - ((k : ℝ) + 1) * dist x y
  have h_bdd : ∀ k x, BddAbove (Set.range (g k x)) := by
    intro k x
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : f y ≤ M := (abs_le.mp (hM y)).2
    have h2 : 0 ≤ ((k : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
    dsimp [g]
    linarith
  let φ : ℕ → X → ℝ := fun k x => ⨆ y : X, g k x y
  have h_ge : ∀ k x, f x ≤ φ k x := by
    intro k x
    have hgx : g k x x = f x := by
      simp [g]
    rw [← hgx]
    exact le_ciSup (h_bdd k x) x
  have h_le_M : ∀ k x, φ k x ≤ M := by
    intro k x
    refine ciSup_le fun y => ?_
    have h1 : f y ≤ M := (abs_le.mp (hM y)).2
    have h2 : 0 ≤ ((k : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
    dsimp [g]
    linarith
  refine ⟨φ, ?_, ?_⟩
  · intro k
    refine ⟨⟨M, fun x => abs_le.mpr ⟨?_, h_le_M k x⟩⟩, ⟨(k + 1 : ℕ), ?_⟩⟩
    · exact le_trans (abs_le.mp (hM x)).1 (h_ge k x)
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x₁ x₂
      have h_sub : ∀ a b : X, φ k a - φ k b ≤ ((k : ℝ) + 1) * dist a b := by
        intro a b
        rw [sub_le_iff_le_add]
        refine ciSup_le fun y => ?_
        have h_tri : dist b y ≤ dist a b + dist a y := by
          simpa [dist_comm] using dist_triangle b a y
        have hk : 0 ≤ (k : ℝ) + 1 := by positivity
        have h_mul : ((k : ℝ) + 1) * dist b y ≤ ((k : ℝ) + 1) * (dist a b + dist a y) :=
          mul_le_mul_of_nonneg_left h_tri hk
        have h_sup : g k b y ≤ φ k b := le_ciSup (h_bdd k b) y
        dsimp [g] at h_sup ⊢
        linarith
      rw [Real.dist_eq]
      have h12 := h_sub x₁ x₂
      have h21 : φ k x₂ - φ k x₁ ≤ ((k : ℝ) + 1) * dist x₁ x₂ := by
        simpa [dist_comm] using h_sub x₂ x₁
      have h_abs : |φ k x₁ - φ k x₂| ≤ ((k : ℝ) + 1) * dist x₁ x₂ :=
        abs_sub_le_iff.mpr ⟨h12, h21⟩
      simpa [Nat.cast_add, Nat.cast_one] using h_abs
  · intro x
    refine ⟨?_, ?_⟩
    · intro a b hab
      refine ciSup_le fun y => ?_
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hab 1
      have h_mul : ((a : ℝ) + 1) * dist x y ≤ ((b : ℝ) + 1) * dist x y :=
        mul_le_mul_of_nonneg_right hab' dist_nonneg
      have h_sup : g a x y ≤ φ a x := le_ciSup (h_bdd a x) y
      dsimp [g] at h_sup ⊢
      linarith
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, h_cont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M) / δ)
      refine ⟨N, fun n hn => ?_⟩
      have h_upper : φ n x ≤ f x + ε / 2 := by
        refine ciSup_le fun y => ?_
        by_cases hy : dist y x < δ
        · have hfy : dist (f y) (f x) < ε / 2 := h_cont hy
          rw [Real.dist_eq] at hfy
          have hfy' : f y - f x < ε / 2 := lt_of_le_of_lt (le_abs_self _) hfy
          have h2 : 0 ≤ ((n : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
          dsimp [g]
          linarith
        · have hy' : δ ≤ dist x y := by
            rw [dist_comm]
            exact le_of_not_gt hy
          have hn' : (2 * M) / δ < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
            linarith
          have h_prod : 2 * M < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hn'
          have h_dist_mul : ((n : ℝ) + 1) * δ ≤ ((n : ℝ) + 1) * dist x y :=
            mul_le_mul_of_nonneg_left hy' (by positivity)
          have h1 : f y ≤ M := (abs_le.mp (hM y)).2
          have hfx : -M ≤ f x := (abs_le.mp (hM x)).1
          dsimp [g]
          linarith
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h_ge n x))]
      linarith
