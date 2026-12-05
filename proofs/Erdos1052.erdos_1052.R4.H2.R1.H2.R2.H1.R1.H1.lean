import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1

theorem OMAgi_indep {α : Type} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (hsym : ∀ x y, r x y → r y x) (k : ℕ) :
    ∀ X : Finset α, (∀ x ∈ X, (X.filter (fun y => y ≠ x ∧ r x y)).card ≤ k) →
      ∃ W ⊆ X, X.card ≤ (k + 1) * W.card ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ r x y := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hdeg
    rcases Finset.eq_empty_or_nonempty X with hX | ⟨x, hx⟩
    · subst hX
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    have hss : X.filter (fun y => y ≠ x ∧ ¬ r x y) ⊂ X := by
      refine Finset.filter_ssubset.2 ⟨x, hx, ?_⟩
      simp
    have hdeg' : ∀ z ∈ X.filter (fun y => y ≠ x ∧ ¬ r x y),
        ((X.filter (fun y => y ≠ x ∧ ¬ r x y)).filter (fun y => y ≠ z ∧ r z y)).card ≤ k := by
      intro z hz
      refine le_trans (Finset.card_le_card ?_) (hdeg z (Finset.mem_filter.1 hz).1)
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy1).1, hy2⟩
    obtain ⟨W', hW'sub, hW'card, hW'ind⟩ := ih _ hss hdeg'
    have hxW' : x ∉ W' := by
      intro h
      exact (Finset.mem_filter.1 (hW'sub h)).2.1 rfl
    refine ⟨insert x W', ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx
      · exact (Finset.mem_filter.1 (hW'sub hy)).1
    · rw [Finset.card_insert_of_notMem hxW']
      have hsplit : (X.filter (fun y => y ≠ x ∧ ¬ r x y)).card +
          (X.filter (fun y => ¬ (y ≠ x ∧ ¬ r x y))).card = X.card :=
        Finset.card_filter_add_card_filter_not _
      have hrest : (X.filter (fun y => ¬ (y ≠ x ∧ ¬ r x y))).card ≤ k + 1 := by
        have hsub : X.filter (fun y => ¬ (y ≠ x ∧ ¬ r x y)) ⊆
            insert x (X.filter (fun y => y ≠ x ∧ r x y)) := by
          intro y hy
          obtain ⟨hyX, hyn⟩ := Finset.mem_filter.1 hy
          by_cases hyx : y = x
          · exact Finset.mem_insert.2 (Or.inl hyx)
          · refine Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨hyX, hyx, ?_⟩))
            by_contra hr
            exact hyn ⟨hyx, hr⟩
        refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
        exact Nat.succ_le_succ (hdeg x hx)
      have : (k + 1) * (W'.card + 1) = (k + 1) * W'.card + (k + 1) := by ring
      omega
    · intro y hy z hz hyz
      rcases Finset.mem_insert.1 hy with hyx | hyW
      · rcases Finset.mem_insert.1 hz with hzx | hzW
        · exact absurd (hyx.trans hzx.symm) hyz
        · rw [hyx]
          exact (Finset.mem_filter.1 (hW'sub hzW)).2.2
      · rcases Finset.mem_insert.1 hz with hzx | hzW
        · rw [hzx]
          intro h
          exact (Finset.mem_filter.1 (hW'sub hyW)).2.2 (hsym _ _ h)
        · exact hW'ind y hyW z hzW hyz

theorem OMAfg_main (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ q ∈ S, f q ≠ q) :
    ∃ T ⊆ S, Set.InjOn f (T : Set ℕ) ∧ Disjoint T (T.image f) ∧
      (S.image f).card ≤ 3 * T.card := by
  classical
  have hch : ∀ y : ℕ, ∃ x : ℕ, y ∈ S.image f → (x ∈ S ∧ f x = y) := by
    intro y
    by_cases hy : y ∈ S.image f
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hch
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = (S.image f).image g := ⟨_, rfl⟩
  have hRS : R ⊆ S := by
    intro x hx
    rw [hR] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hg y hy).1
  have hfg : ∀ y ∈ S.image f, f (g y) = y := fun y hy => (hg y hy).2
  have hRinj : Set.InjOn f (R : Set ℕ) := by
    intro x hx x' hx' hxx
    rw [Finset.mem_coe, hR] at hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hx'
    rw [hfg y hy, hfg y' hy'] at hxx
    rw [hxx]
  have hRcard : R.card = (S.image f).card := by
    rw [hR]
    apply Finset.card_image_of_injOn
    intro y hy y' hy' hyy
    have h1 := hfg y (Finset.mem_coe.1 hy)
    have h2 := hfg y' (Finset.mem_coe.1 hy')
    have hyy' : g y = g y' := hyy
    calc y = f (g y) := h1.symm
      _ = f (g y') := by rw [hyy']
      _ = y' := h2
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ → Prop, ∀ x y, r x y ↔ (f x = y ∨ f y = x) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hsym : ∀ x y, r x y → r y x := by
    intro x y h
    rcases (hr x y).1 h with h | h
    · exact (hr y x).2 (Or.inr h)
    · exact (hr y x).2 (Or.inl h)
  have hdeg : ∀ x ∈ R, (R.filter (fun y => y ≠ x ∧ r x y)).card ≤ 2 := by
    intro x _
    have hsub : R.filter (fun y => y ≠ x ∧ r x y) ⊆
        {f x} ∪ R.filter (fun y => f y = x) := by
      intro y hy
      obtain ⟨hyR, _, hor⟩ := Finset.mem_filter.1 hy
      rcases (hr x y).1 hor with h | h
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_singleton.2 h.symm))
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hyR, h⟩))
    have hone : (R.filter (fun y => f y = x)).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      obtain ⟨haR, hax⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbR, hbx⟩ := Finset.mem_filter.1 hb
      exact hRinj (Finset.mem_coe.2 haR) (Finset.mem_coe.2 hbR) (hax.trans hbx.symm)
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hu
    omega
  obtain ⟨W, hWsub, hWcard, hWind⟩ := OMAgi_indep r hsym 2 R hdeg
  refine ⟨W, fun x hx => hRS (hWsub hx), ?_, ?_, ?_⟩
  · intro x hx x' hx' hxx
    exact hRinj (Finset.mem_coe.2 (hWsub (Finset.mem_coe.1 hx)))
      (Finset.mem_coe.2 (hWsub (Finset.mem_coe.1 hx'))) hxx
  · rw [Finset.disjoint_left]
    intro y hyT hyim
    obtain ⟨x, hxT, hxy⟩ := Finset.mem_image.1 hyim
    have hne : x ≠ y := by
      intro hxe
      rw [← hxe] at hxy
      exact hf x (hRS (hWsub hxT)) hxy
    exact hWind x hxT y hyT hne ((hr x y).2 (Or.inl hxy))
  · rw [← hRcard]
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1.H1 := by
  intro S f hf
  exact OMAfg_main S f hf
