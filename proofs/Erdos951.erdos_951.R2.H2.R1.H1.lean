import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  intro a P F hmono hrat
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp hrat
  refine Filter.eventually_atTop.mpr ⟨max (Y0 : ℝ) 0, ?_⟩
  intro x hx hEx
  have hx0 : (0 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hxY : (Y0 : ℝ) ≤ x := (le_max_left _ _).trans hx
  by_cases hexj : ∃ j, x < a j
  · let j := Nat.find hexj
    have hj : x < a j := Nat.find_spec hexj
    have hmin : ∀ i, i < j → a i ≤ x :=
      fun i hi => le_of_not_gt (Nat.find_min hexj hi)
    obtain ⟨y, hxy, hym⟩ := exists_rat_btwn (lt_min hj (Nat.lt_floor_add_one x))
    obtain ⟨hyaj, hyfloor⟩ := lt_min_iff.mp hym
    have hfloor : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ :=
      (Nat.floor_eq_iff (hx0.trans hxy.le)).mpr ⟨(Nat.floor_le hx0).trans hxy.le, hyfloor⟩
    have hyY : Y0 ≤ y := by exact_mod_cast hxY.trans hxy.le
    have hset : {i : ℕ | a i ≤ x} = {i : ℕ | a i ≤ (y : ℝ)} := by
      ext i
      show a i ≤ x ↔ a i ≤ (y : ℝ)
      refine ⟨fun hi => hi.trans hxy.le, fun hi => ?_⟩
      exact hmin i (lt_of_not_ge fun hji => (hyaj.trans_le (hmono.monotone hji)).not_ge hi)
    rw [hset, ← hfloor]
    apply hY0 y hyY
    obtain ⟨i, hi, hPi⟩ := hEx
    exact ⟨i, hi.trans hxy.le, hfloor.symm ▸ hPi⟩
  · have hall : ∀ j, a j ≤ x :=
      fun j => le_of_not_gt (fun h => hexj ⟨j, h⟩)
    have hset : {i : ℕ | a i ≤ x} = Set.univ := by
      ext i
      simp [hall i]
    rw [hset, Set.Infinite.ncard Set.infinite_univ]
    exact Nat.zero_le _
