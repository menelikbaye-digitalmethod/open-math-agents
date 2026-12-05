import OMAStatements.S_arxiv_2302_11067

open OMA.S_arxiv_2302_11067

private def HasNeighbor (u : ℤ → ℕ) : Prop :=
  ∀ j : ℤ, 2 ≤ u j → 0 < u (j - 1) ∨ 0 < u (j + 1)

private lemma move_preserves {u v : ℤ → ℕ} (h : Move u v) (hu : HasNeighbor u) :
    HasNeighbor v := by
  rcases h with ⟨i, l, r, _, _, hli, hir, hul, hur, hleft, hright, hv⟩
  intro j hj
  have hjl : j ≠ l := by
    intro h; have := hv l; rw [h] at hj; split_ifs at this <;> omega
  have hjr : j ≠ r := by
    intro h; have := hv r; rw [h] at hj; split_ifs at this <;> omega
  have huj : 2 ≤ u j := by
    have := hv j; split_ifs at this <;> omega
  by_cases h1 : j = i ∨ j = i - 1
  · left
    have hl_le : l ≤ j - 1 := by
      rcases h1 with rfl | rfl
      · omega
      · have hne : l ≠ i - 1 := by intro h; rw [← h] at huj; omega
        omega
    have hstep := hv (j - 1)
    by_cases hle : l = j - 1
    · rw [← hle] at hstep ⊢; split_ifs at hstep <;> omega
    · have hpos : 0 < u (j - 1) := hleft (j - 1) (by omega) (by omega)
      split_ifs at hstep <;> omega
  · by_cases h2 : j = i + 1 ∨ j = i + 2
    · right
      have hr_ge : j + 1 ≤ r := by
        rcases h2 with rfl | rfl
        · omega
        · have hne : r ≠ i + 2 := by intro h; rw [← h] at huj; omega
          omega
      have hstep := hv (j + 1)
      by_cases hre : r = j + 1
      · rw [← hre] at hstep ⊢; split_ifs at hstep <;> omega
      · have hpos : 0 < u (j + 1) := hright (j + 1) (by omega) (by omega)
        split_ifs at hstep <;> omega
    · rcases hu j huj with hL | hR
      · left; have := hv (j - 1); split_ifs at this <;> omega
      · right; have := hv (j + 1); split_ifs at this <;> omega

private lemma reach_preserves {s t : ℤ → ℕ} (h : Relation.ReflTransGen Move s t)
    (hs : HasNeighbor s) : HasNeighbor t := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact move_preserves hstep ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11067.main := by
  intro s t a b hab hs hreach hterm j
  have hbase : HasNeighbor s := by
    intro k hk
    have hkpos : 0 < s k := by omega
    have hkab : a ≤ k ∧ k ≤ b := (hs k).mp hkpos
    by_cases hka : k = a
    · right; exact (hs (k + 1)).mpr (by omega)
    · left; exact (hs (k - 1)).mpr (by omega)
  have ht : HasNeighbor t := reach_preserves hreach hbase
  by_contra hgt
  rcases ht j (by omega) with hL | hR
  · rcases hterm (j - 1) with h0 | h1
    · omega
    · have : j - 1 + 1 = j := by ring
      rw [this] at h1; omega
  · rcases hterm j with h0 | h1 <;> omega
