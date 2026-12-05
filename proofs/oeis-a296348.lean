import OMAStatements.S_oeis_a296348

open OMA.S_oeis_a296348
open scoped BigOperators

private theorem shell_mono : Monotone shellStart := by
  intro a b hab
  unfold shellStart
  gcongr

private theorem shell_next (r : ℕ) (hr : 0 < r) :
    shellStart (r + 1) = shellStart r + 6 * r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [shellStart, Nat.succ_eq_add_one]
  ring

private theorem shell_ge (r : ℕ) : r ≤ shellStart r := by
  cases r with
  | zero => omega
  | succ k =>
    simp [shellStart]
    nlinarith

private theorem shell_radius {i r : ℕ} (hl : shellStart r ≤ i)
    (hu : i < shellStart (r + 1)) :
    Nat.findGreatest (fun s => shellStart s ≤ i) i = r := by
  apply le_antisymm _ (Nat.le_findGreatest ((shell_ge r).trans hl) hl)
  have hp := Nat.findGreatest_spec (P := fun s => shellStart s ≤ i) ((shell_ge r).trans hl) hl
  by_contra! h
  exact (not_le_of_gt hu) ((shell_mono (by omega : r + 1 ≤ _)).trans hp)

private theorem at_corner {r : ℕ} (hr : 0 < r) :
    spiral (shellStart r + (3 * r - 1)) = (-(r : ℤ), (r : ℤ)) := by
  have hq : (3 * r - 1) / r = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have ht := Nat.mod_add_div (3 * r - 1) r
  rw [hq] at ht
  have ht' : (((3 * r - 1) % r : ℕ) : ℤ) = (r : ℤ) - 1 := by
    have : (3 * r - 1) % r + 1 = r := by omega
    have hc : (((3 * r - 1) % r : ℕ) : ℤ) + 1 = r := by exact_mod_cast this
    omega
  have hi : shellStart r + (3 * r - 1) ≠ 0 := by have := shell_ge r; omega
  rw [spiral, if_neg hi, shell_radius (r := r) (by omega) (by rw [shell_next r hr]; omega)]
  simp only [Nat.add_sub_cancel_left, hq, ht']
  congr 1
  omega

private theorem shell_coords {i r : ℕ} (hi : i ≠ 0)
    (hr : Nat.findGreatest (fun s => shellStart s ≤ i) i = r) (hp : 0 < r) :
    -(r : ℤ) ≤ (spiral i).1 ∧ (spiral i).2 ≤ r := by
  have ht := Nat.mod_lt (i - shellStart r) hp
  rw [spiral, if_neg hi, hr]
  dsimp only
  split <;> omega

-- At the first corner on the axis, an earlier aligned point off the axis
-- must lie on the same horizontal line, between the corner and the vertical axis.
private theorem before_corner {r j : ℕ} (hr : 0 < r)
    (hj : j < shellStart r + (3 * r - 1))
    (ha : Aligned (spiral (shellStart r + (3 * r - 1))) (spiral j))
    (hz : ¬ OnAxis (spiral j)) :
    (spiral j).2 = r ∧ -(r : ℤ) < (spiral j).1 ∧ (spiral j).1 ≤ 0 := by
  rw [at_corner hr] at ha
  simp only [Aligned] at ha
  unfold OnAxis at hz
  by_cases hj0 : j = 0
  · simp [hj0, spiral] at hz
  let s := Nat.findGreatest (fun s => shellStart s ≤ j) j
  have hs : shellStart s ≤ j :=
    Nat.findGreatest_spec (P := fun s => shellStart s ≤ j) (m := 1)
      (by omega) (by simp [shellStart]; omega)
  have hspos : 0 < s :=
    Nat.le_findGreatest (P := fun s => shellStart s ≤ j) (m := 1)
      (by omega) (by simp [shellStart]; omega)
  have hsr : s ≤ r := by
    by_contra! h
    have := (shell_mono (show r + 1 ≤ s by omega)).trans hs
    rw [shell_next r hr] at this
    omega
  by_cases h : s = r
  · rw [h] at hs
    have hq : (j - shellStart r) / r < 3 := (Nat.div_lt_iff_lt_mul hr).2 (by omega)
    have ht := Nat.mod_lt (j - shellStart r) hr
    have hd := Nat.mod_add_div (j - shellStart r) r
    rw [spiral, if_neg hj0, show Nat.findGreatest (fun s => shellStart s ≤ j) j = r from h] at ha hz ⊢
    dsimp only at ha hz ⊢
    generalize (j - shellStart r) / r = q at hq hd ha hz ⊢
    interval_cases q <;> simp at ha hz hd ⊢ <;> omega
  · obtain ⟨hx, hy⟩ := shell_coords hj0 (rfl : _ = s) hspos
    have hlt : s < r := lt_of_le_of_ne hsr h
    have hc : (s : ℤ) < (r : ℤ) := by exact_mod_cast hlt
    omega

private noncomputable def greedy (i : ℕ) : ℕ := by
  classical
  exact Nat.strongRecOn i fun n prev =>
    sInf {m | ∀ j (hj : j < n), Aligned (spiral n) (spiral j) → prev j hj ≠ m}

private theorem greedy_least (i : ℕ) :
    IsLeast {m | Eligible greedy i m} (greedy i) := by
  classical
  have hn : {m | Eligible greedy i m}.Nonempty := by
    refine ⟨(∑ j ∈ Finset.range i, greedy j) + 1, ?_⟩
    intro j hj _ he
    have := Finset.single_le_sum (f := greedy) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)
    omega
  have he : greedy i = sInf {m | Eligible greedy i m} := by
    unfold greedy
    rw [Nat.strongRecOn_eq]
    rfl
  rw [he]
  exact isLeast_csInf hn

private theorem same_color {i j : ℕ} (h : greedy i = greedy j)
    (ha : Aligned (spiral i) (spiral j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((greedy_least j).1 i hij (by
      unfold Aligned at *; omega) h)
  · exact hij
  · exact False.elim ((greedy_least i).1 j hij ha h.symm)

private theorem axis_same {i j : ℕ} (hi : OnAxis (spiral i)) (hj : OnAxis (spiral j))
    (h : greedy i = greedy j) : i = j :=
  same_color h (Or.inr (Or.inr (hi.trans hj.symm)))

private theorem eventual (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, OnAxis (spiral i) → m ≤ greedy i := by
  induction m with
  | zero => exact ⟨0, fun _ _ _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ i, OnAxis (spiral i) ∧ greedy i = m
    · obtain ⟨k, hk, hm⟩ := h
      refine ⟨max N (k + 1), fun i hi hz => ?_⟩
      have hl := hN i (by omega) hz
      by_contra! he
      have := axis_same hz hk (by omega)
      omega
    · exact ⟨N, fun i hi hz => by
        have := hN i hi hz
        by_contra! he
        exact h ⟨i, hz, by omega⟩⟩

private theorem blockers (m N : ℕ)
    (hN : ∀ i ≥ N, OnAxis (spiral i) → m ≤ greedy i)
    (hm : ¬ ∃ i, OnAxis (spiral i) ∧ greedy i = m) :
    ∀ r ≥ N + 1, ∃ j, greedy j = m ∧ (spiral j).2 = (r : ℤ) ∧
      -(r : ℤ) < (spiral j).1 ∧ (spiral j).1 ≤ 0 := by
  intro r hr
  let i := shellStart r + (3 * r - 1)
  have hi : OnAxis (spiral i) := by
    change OnAxis (spiral (shellStart r + (3 * r - 1)))
    rw [at_corner (by omega : 0 < r)]
    simp [OnAxis]
  have hl := hN i (by have := shell_ge r; dsimp [i]; omega) hi
  have he : ¬ Eligible greedy i m := by
    intro he
    exact hm ⟨i, hi, le_antisymm ((greedy_least i).2 he) hl⟩
  unfold Eligible at he
  push Not at he
  obtain ⟨j, hj, ha, hc⟩ := he
  exact ⟨j, hc, before_corner (by omega) hj ha (fun hz => hm ⟨j, hz, hc⟩)⟩

-- An injective list of R - A numbers below R omits only A terms of the full sum.
private theorem sum_lower {A R : ℕ} (hAR : A ≤ R) (f : ℕ → ℕ)
    (hf : ∀ r ∈ Finset.Ico A R, f r < R)
    (hinj : Set.InjOn f (Finset.Ico A R : Finset ℕ)) :
    (∑ r ∈ Finset.range R, r) ≤ (∑ r ∈ Finset.Ico A R, f r) + A * R := by
  classical
  let t := (Finset.Ico A R).image f
  have ht : t ⊆ Finset.range R := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hf r hr)
  have hc : (Finset.range R \ t).card = A := by
    rw [Finset.card_sdiff_of_subset ht, Finset.card_range, Finset.card_image_of_injOn hinj,
      Nat.card_Ico]
    omega
  have hsum : (∑ y ∈ Finset.range R \ t, y) ≤ A * R := by
    calc
      _ ≤ ∑ _y ∈ Finset.range R \ t, R := by
        apply Finset.sum_le_sum
        intro y hy
        exact Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1)
      _ = _ := by simp [hc]
  have hadd := Finset.sum_sdiff (f := fun y : ℕ => y) ht
  change (∑ y ∈ Finset.range R \ t, y) + (∑ y ∈ t, y) = _ at hadd
  rw [show (∑ y ∈ t, y) = ∑ r ∈ Finset.Ico A R, f r from Finset.sum_image hinj] at hadd
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a296348.main := by
  classical
  refine ⟨greedy, greedy_least, fun m => ?_⟩
  suffices h : ∃ i, OnAxis (spiral i) ∧ greedy i = m by
    obtain ⟨i, hi, hm⟩ := h
    exact ⟨i, ⟨hi, hm⟩, fun j ⟨hj, he⟩ => axis_same hj hi (he.trans hm.symm)⟩
  by_contra hm
  obtain ⟨N, hN⟩ := eventual m
  let A := N + 1
  let R := 8 * A + 1
  have hAR : A ≤ R := by dsimp [R]; omega
  let s := Finset.Ico A R
  have hb : ∀ r : s, ∃ j, greedy j = m ∧ (spiral j).2 = (r.val : ℤ) ∧
      -(r.val : ℤ) < (spiral j).1 ∧ (spiral j).1 ≤ 0 :=
    fun r => blockers m N hN hm r.val (Finset.mem_Ico.mp r.property).1
  choose j hj using hb
  let k (r : ℕ) := if h : r ∈ s then j ⟨r, h⟩ else 0
  have hk (r : ℕ) (hr : r ∈ s) : greedy (k r) = m ∧ (spiral (k r)).2 = (r : ℤ) ∧
      -(r : ℤ) < (spiral (k r)).1 ∧ (spiral (k r)).1 ≤ 0 := by
    simpa only [k, dif_pos hr] using hj ⟨r, hr⟩
  let x (r : ℕ) := (-(spiral (k r)).1).toNat
  let z (r : ℕ) := ((spiral (k r)).1 + (spiral (k r)).2).toNat
  have hx r (hr : r ∈ s) : (x r : ℤ) = -(spiral (k r)).1 := by
    have := (hk r hr).2.2.2
    exact Int.toNat_of_nonneg (by omega)
  have hz r (hr : r ∈ s) : (z r : ℤ) = (spiral (k r)).1 + (spiral (k r)).2 := by
    obtain ⟨_, hy, hl, _⟩ := hk r hr
    exact Int.toNat_of_nonneg (by omega)
  have hsum r (hr : r ∈ s) : x r + z r = r := by
    have := hx r hr
    have := hz r hr
    have := (hk r hr).2.1
    omega
  have hbound (f : ℕ → ℕ) (hf : ∀ r ∈ s, f r ≤ r) : ∀ r ∈ s, f r < R :=
    fun r hr => (hf r hr).trans_lt (Finset.mem_Ico.mp hr).2
  have hinj (f : ℕ → ℕ)
      (hf : ∀ r ∈ s, ∀ t ∈ s, f r = f t →
        Aligned (spiral (k r)) (spiral (k t))) :
      Set.InjOn f (s : Set ℕ) := by
    intro r hr t ht he
    have hkrt := same_color ((hk r hr).1.trans (hk t ht).1.symm) (hf r hr t ht he)
    have h₁ := (hk r hr).2.1
    have h₂ := (hk t ht).2.1
    rw [hkrt] at h₁
    omega
  have hxs := sum_lower hAR x (hbound x (fun r hr => by have := hsum r hr; omega))
    (hinj x (fun r hr t ht he => Or.inl (by have := hx r hr; have := hx t ht; omega)))
  have hzs := sum_lower hAR z (hbound z (fun r hr => by have := hsum r hr; omega))
    (hinj z (fun r hr t ht he => Or.inr (Or.inr (by
      have := hz r hr
      have := hz t ht
      omega))))
  -- Both coordinate lists occupy almost all of the range, but their pointwise
  -- sums give only one radius per shell.
  have htotal : (∑ r ∈ s, x r) + (∑ r ∈ s, z r) ≤ ∑ r ∈ Finset.range R, r := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2) (fun _ _ _ => Nat.zero_le _)
  have hfull := Finset.sum_range_id_mul_two R
  have hR : R - 1 = 8 * A := by rfl
  rw [hR] at hfull
  change (∑ r ∈ s, x r) + _ ≥ _ at hxs
  change (∑ r ∈ s, z r) + _ ≥ _ at hzs
  have hpos : 0 < A * R := Nat.mul_pos (by dsimp [A]; omega) (by dsimp [R]; omega)
  nlinarith only [hxs, hzs, htotal, hfull, hpos]
