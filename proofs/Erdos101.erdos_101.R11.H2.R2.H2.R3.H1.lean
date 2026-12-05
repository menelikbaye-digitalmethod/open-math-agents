import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R3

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

open scoped Classical in
theorem OMAgi_main (η : ℝ) (Z : Finset ℂ) (Q : Finset (Finset ℂ))
    (h4 : ∀ F ∈ Q, F.card = 4)
    (hbig : η ^ 2 * (Z.card : ℝ) ≤
        (Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
          F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2)).card) :
    ∃ (W : Finset ℂ) (A B : ℂ → Finset ℂ), W ⊆ Z ∧
        η ^ 2 * (Z.card : ℝ) ≤ 8 * (W.card : ℝ) ∧
        Set.InjOn A (W : Set ℂ) ∧ Set.InjOn B (W : Set ℂ) ∧
        ∀ w ∈ W, A w ∈ Q ∧ B w ∈ Q ∧ A w ≠ B w ∧
          (0 : ℂ) ∈ A w ∧ w ∈ A w ∧ (1 : ℂ) ∈ B w ∧ w ∈ B w := by
  have hch : ∀ w : ℂ, ∃ FF : Finset ℂ × Finset ℂ,
      (∃ F1 ∈ Q, ∃ F2 ∈ Q, F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2) →
      (FF.1 ∈ Q ∧ FF.2 ∈ Q ∧ FF.1 ≠ FF.2 ∧ (0 : ℂ) ∈ FF.1 ∧ w ∈ FF.1 ∧
        (1 : ℂ) ∈ FF.2 ∧ w ∈ FF.2) := by
    intro w
    by_cases h : ∃ F1 ∈ Q, ∃ F2 ∈ Q, F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2
    · obtain ⟨F1, h1, F2, h2, hne, a1, a2, a3, a4⟩ := h
      exact ⟨(F1, F2), fun _ => ⟨h1, h2, hne, a1, a2, a3, a4⟩⟩
    · exact ⟨(∅, ∅), fun h' => absurd h' h⟩
  choose g hg using hch
  obtain ⟨X, hXeq⟩ : ∃ X : Finset ℂ, X = Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
      F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2) := ⟨_, rfl⟩
  have hbig' : η ^ 2 * (Z.card : ℝ) ≤ (X.card : ℝ) := by rw [hXeq]; exact hbig
  have hXZ : X ⊆ Z := by rw [hXeq]; exact Finset.filter_subset _ _
  have hX : ∀ w ∈ X,
      (g w).1 ∈ Q ∧ (g w).2 ∈ Q ∧ (g w).1 ≠ (g w).2 ∧ (0 : ℂ) ∈ (g w).1 ∧ w ∈ (g w).1 ∧
        (1 : ℂ) ∈ (g w).2 ∧ w ∈ (g w).2 := by
    intro w hw
    rw [hXeq] at hw
    exact hg w (Finset.mem_filter.1 hw).2
  obtain ⟨r, hr⟩ : ∃ r : ℂ → ℂ → Prop,
      ∀ x y, r x y ↔ ((g x).1 = (g y).1 ∨ (g x).2 = (g y).2) := ⟨_, fun _ _ => Iff.rfl⟩
  have hsym : ∀ x y, r x y → r y x := by
    intro x y h
    rcases (hr x y).1 h with h | h
    · exact (hr y x).2 (Or.inl h.symm)
    · exact (hr y x).2 (Or.inr h.symm)
  have hdeg : ∀ x ∈ X, (X.filter (fun y => y ≠ x ∧ r x y)).card ≤ 6 := by
    intro x hx
    have hx' := hX x hx
    have hsub : X.filter (fun y => y ≠ x ∧ r x y) ⊆
        ((g x).1.erase x) ∪ ((g x).2.erase x) := by
      intro y hy
      obtain ⟨hyX, hyx, hor⟩ := Finset.mem_filter.1 hy
      have hy' := hX y hyX
      rcases (hr x y).1 hor with h | h
      · refine Finset.mem_union.2 (Or.inl (Finset.mem_erase.2 ⟨hyx, ?_⟩))
        rw [h]
        exact hy'.2.2.2.2.1
      · refine Finset.mem_union.2 (Or.inr (Finset.mem_erase.2 ⟨hyx, ?_⟩))
        rw [h]
        exact hy'.2.2.2.2.2.2
    have c1 : ((g x).1.erase x).card = 3 := by
      rw [Finset.card_erase_of_mem hx'.2.2.2.2.1, h4 _ hx'.1]
    have c2 : ((g x).2.erase x).card = 3 := by
      rw [Finset.card_erase_of_mem hx'.2.2.2.2.2.2, h4 _ hx'.2.1]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨W, hWsub, hWcard, hWind⟩ := OMAgi_indep r hsym 6 X hdeg
  refine ⟨W, fun w => (g w).1, fun w => (g w).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => hXZ (hWsub hw)
  · have h1 : (X.card : ℝ) ≤ 7 * (W.card : ℝ) := by exact_mod_cast hWcard
    have h2 : (0 : ℝ) ≤ (W.card : ℝ) := by positivity
    linarith
  · intro x hx y hy hxy
    by_contra hne
    exact hWind x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hne ((hr x y).2 (Or.inl hxy))
  · intro x hx y hy hxy
    by_contra hne
    exact hWind x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hne ((hr x y).2 (Or.inr hxy))
  · intro w hw
    exact hX w (hWsub hw)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3.H1 := by
  intro η Z Q h4 hbig
  exact OMAgi_main η Z Q h4 hbig
