import OMAStatements.S_mo_330798

namespace OMA.P_mo_330798

private def shift (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + t, p.2)

private lemma continuous_shift (t : ℝ) : Continuous (shift t) :=
  (continuous_fst.add continuous_const).prodMk continuous_snd

private lemma exists_pos_le_dist {A B : Set (ℝ × ℝ)}
    (hAc : IsCompact A) (hAne : A.Nonempty)
    (hBc : IsCompact B) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ A, ∀ b ∈ B, d ≤ dist a b := by
  have hprod : IsCompact (A ×ˢ B) := hAc.prod hBc
  have hne : (A ×ˢ B).Nonempty := hAne.prod hBne
  have hcont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => dist p.1 p.2) (A ×ˢ B) :=
    continuous_dist.continuousOn
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := hprod.exists_isMinOn hne hcont
  have hne_ab : a₀ ≠ b₀ := fun h => Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
  refine ⟨dist a₀ b₀, dist_pos.mpr hne_ab, fun a ha b hb => ?_⟩
  exact hmin (Set.mk_mem_prod ha hb)

private lemma exists_mem_Ioo_notMem :
    ∀ (l : List ℝ) (a b : ℝ), a < b → ∃ y : ℝ, a < y ∧ y < b ∧ y ∉ l
  | [], a, b, hab => ⟨(a + b) / 2, by linarith, by linarith, by simp⟩
  | c :: cs, a, b, hab => by
    by_cases hca : a < c
    · obtain ⟨y, hya, hyc, hyn⟩ := exists_mem_Ioo_notMem cs a (min b c) (lt_min hab hca)
      refine ⟨y, hya, lt_of_lt_of_le hyc (min_le_left _ _), ?_⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hcs
      · exact (lt_of_lt_of_le hyc (min_le_right _ _)).false
      · exact hyn hcs
    · obtain ⟨y, hya, hyb, hyn⟩ := exists_mem_Ioo_notMem cs a b hab
      refine ⟨y, hya, hyb, ?_⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hcs
      · linarith
      · exact hyn hcs

private def AxisStep (p q : ℝ × ℝ) : Prop := p.1 = q.1 ∨ p.2 = q.2

private def segPoints (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { z | (p.1 = q.1 ∧ z.1 = p.1 ∧ min p.2 q.2 ≤ z.2 ∧ z.2 ≤ max p.2 q.2) ∨
        (p.2 = q.2 ∧ z.2 = p.2 ∧ min p.1 q.1 ≤ z.1 ∧ z.1 ≤ max p.1 q.1) }

private lemma isClosed_segPoints (p q : ℝ × ℝ) : IsClosed (segPoints p q) := by
  have h1 : IsClosed { z : ℝ × ℝ | p.1 = q.1 ∧ z.1 = p.1 ∧ min p.2 q.2 ≤ z.2 ∧ z.2 ≤ max p.2 q.2 } :=
    isClosed_const.and ((isClosed_eq continuous_fst continuous_const).and
      ((isClosed_le continuous_const continuous_snd).and
       (isClosed_le continuous_snd continuous_const)))
  have h2 : IsClosed { z : ℝ × ℝ | p.2 = q.2 ∧ z.2 = p.2 ∧ min p.1 q.1 ≤ z.1 ∧ z.1 ≤ max p.1 q.1 } :=
    isClosed_const.and ((isClosed_eq continuous_snd continuous_const).and
      ((isClosed_le continuous_const continuous_fst).and
       (isClosed_le continuous_fst continuous_const)))
  exact h1.union h2

private def IsAxisPath (U : Set (ℝ × ℝ)) : List (ℝ × ℝ) → Prop
  | [] => False
  | [p] => p ∈ U
  | p :: q :: rest => AxisStep p q ∧ segPoints p q ⊆ U ∧ IsAxisPath U (q :: rest)

private def pathPoints : List (ℝ × ℝ) → Set (ℝ × ℝ)
  | [] => ∅
  | [_] => ∅
  | p :: q :: rest => segPoints p q ∪ pathPoints (q :: rest)

private lemma isClosed_pathPoints : ∀ (ps : List (ℝ × ℝ)), IsClosed (pathPoints ps)
  | [] => isClosed_empty
  | [_] => isClosed_empty
  | p :: q :: rest => (isClosed_segPoints p q).union (isClosed_pathPoints (q :: rest))

private lemma isAxisPath_head_mem {U : Set (ℝ × ℝ)} :
    ∀ {ps : List (ℝ × ℝ)} {p : ℝ × ℝ}, IsAxisPath U ps → ps.head? = some p → p ∈ U
  | [], _, h, _ => False.elim h
  | [x], p, h, hp => by simp only [List.head?_cons, Option.some.injEq] at hp; exact hp ▸ h
  | x :: q :: rest, p, ⟨hstep, hseg, _⟩, hp => by
    simp only [List.head?_cons, Option.some.injEq] at hp
    subst hp
    refine hseg ?_
    rcases hstep with h1 | h2
    · exact Or.inl ⟨h1, rfl, min_le_left _ _, le_max_left _ _⟩
    · exact Or.inr ⟨h2, rfl, min_le_left _ _, le_max_left _ _⟩

private lemma isAxisPath_mem_U {U : Set (ℝ × ℝ)} :
    ∀ {ps : List (ℝ × ℝ)} {p : ℝ × ℝ}, IsAxisPath U ps → p ∈ ps → p ∈ U
  | [], _, h, _ => False.elim h
  | [x], p, hx, hp => by simp only [List.mem_singleton] at hp; exact hp ▸ hx
  | x :: q :: rest, p, ⟨hstep, hseg, hrest⟩, hp => by
    rcases List.mem_cons.mp hp with rfl | hmem
    · refine hseg ?_
      rcases hstep with h1 | h2
      · exact Or.inl ⟨h1, rfl, min_le_left _ _, le_max_left _ _⟩
      · exact Or.inr ⟨h2, rfl, min_le_left _ _, le_max_left _ _⟩
    · exact isAxisPath_mem_U hrest hmem

private lemma isAxisPath_snoc_two {U : Set (ℝ × ℝ)} {M u mid w : ℝ × ℝ} :
    ∀ (ps : List (ℝ × ℝ)),
      IsAxisPath U ps → ps.head? = some M → ps.getLast? = some u →
      AxisStep u mid → segPoints u mid ⊆ U →
      AxisStep mid w → segPoints mid w ⊆ U →
      ∃ ps' : List (ℝ × ℝ),
        IsAxisPath U ps' ∧ ps'.head? = some M ∧ ps'.getLast? = some w
  | [], h, _, _, _, _, _, _ => False.elim h
  | [x], _, hhead, hlast, h1, hs1, h2, hs2 => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rcases hhead with rfl
    rcases hlast with rfl
    refine ⟨[x, mid, w], ⟨h1, hs1, h2, hs2, ?_⟩, rfl, rfl⟩
    refine hs2 ?_
    rcases h2 with ha | hb
    · exact Or.inl ⟨ha, ha.symm, min_le_right _ _, le_max_right _ _⟩
    · exact Or.inr ⟨hb, hb.symm, min_le_right _ _, le_max_right _ _⟩
  | x :: y :: rest, ⟨hst, hsg, hrest⟩, hhead, hlast, h1, hs1, h2, hs2 => by
    have hhead_y : (y :: rest).head? = some y := rfl
    have hlast_y : (y :: rest).getLast? = some u := by
      simpa [List.getLast?_cons_cons] using hlast
    obtain ⟨ps', hps', hps'_head, hps'_last⟩ :=
      isAxisPath_snoc_two (y :: rest) hrest hhead_y hlast_y h1 hs1 h2 hs2
    cases ps' with
    | nil => simp at hps'_head
    | cons y' rest' =>
      simp only [List.head?_cons, Option.some.injEq] at hps'_head
      rcases hps'_head.symm with rfl
      refine ⟨x :: y :: rest', ⟨hst, hsg, hps'⟩, hhead, ?_⟩
      simpa [List.getLast?_cons_cons] using hps'_last

private lemma segPoints_ball_strip {y_min y_max : ℝ} (b : ℝ × ℝ) (δ : ℝ)
    (z w : ℝ × ℝ) (hz_strip : y_min ≤ z.2 ∧ z.2 ≤ y_max)
    (hw_strip : y_min ≤ w.2 ∧ w.2 ≤ y_max)
    (_hz_ball : dist z b < δ) (hw_ball : dist w z < δ - dist z b) :
    let U := { p : ℝ × ℝ | (y_min ≤ p.2 ∧ p.2 ≤ y_max) ∧ ∃ b' ∈ ({b} : Set (ℝ × ℝ)), dist p b' < δ }
    let mid : ℝ × ℝ := (w.1, z.2)
    AxisStep z mid ∧ segPoints z mid ⊆ U ∧ AxisStep mid w ∧ segPoints mid w ⊆ U := by
  intro U mid
  have hz1 : |w.1 - z.1| ≤ dist w z := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hz2 : |w.2 - z.2| ≤ dist w z := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  refine ⟨Or.inr rfl, ?_, Or.inl rfl, ?_⟩
  · intro p hp
    have hp_eq : p.2 = z.2 ∧ min z.1 w.1 ≤ p.1 ∧ p.1 ≤ max z.1 w.1 := by
      rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · dsimp [mid] at h1 h2 h3 h4
        rw [min_self] at h3
        rw [max_self] at h4
        exact ⟨by linarith, by rw [← h1, min_self]; linarith, by rw [← h1, max_self]; linarith⟩
      · exact ⟨h2, h3, h4⟩
    have hpx : |p.1 - z.1| ≤ |w.1 - z.1| := by
      rcases le_total z.1 w.1 with hzw | hwz
      · rw [min_eq_left hzw, max_eq_right hzw] at hp_eq
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hwz, max_eq_left hwz] at hp_eq
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have hpz : dist p z < δ - dist z b := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp_eq.1, sub_self, abs_zero]
      exact lt_of_le_of_lt (max_le (hpx.trans hz1) dist_nonneg) hw_ball
    refine ⟨⟨by linarith [hz_strip.1], by linarith [hz_strip.2]⟩, b, rfl, ?_⟩
    exact lt_of_le_of_lt (dist_triangle p z b) (by linarith)
  · intro p hp
    have hp_eq : p.1 = w.1 ∧ min z.2 w.2 ≤ p.2 ∧ p.2 ≤ max z.2 w.2 := by
      rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact ⟨h2, h3, h4⟩
      · dsimp [mid] at h1 h2 h3 h4
        rw [min_self] at h3
        rw [max_self] at h4
        exact ⟨by linarith, by rw [← h1, min_self]; linarith, by rw [← h1, max_self]; linarith⟩
    have hpy : |p.2 - z.2| ≤ |w.2 - z.2| := by
      rcases le_total z.2 w.2 with hzw | hwz
      · rw [min_eq_left hzw, max_eq_right hzw] at hp_eq
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hwz, max_eq_left hwz] at hp_eq
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have hpz : dist p z < δ - dist z b := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp_eq.1]
      exact lt_of_le_of_lt (max_le hz1 (hpy.trans hz2)) hw_ball
    refine ⟨⟨le_trans (le_min hz_strip.1 hw_strip.1) hp_eq.2.1,
        le_trans hp_eq.2.2 (max_le hz_strip.2 hw_strip.2)⟩, b, rfl, ?_⟩
    exact lt_of_le_of_lt (dist_triangle p z b) (by linarith)

private noncomputable def segCross (p q : ℝ × ℝ) (x y : ℝ) : Bool :=
  decide (p.1 = q.1) && decide (p.1 < x) && ((decide (p.2 < y)) != (decide (q.2 < y)))

private noncomputable def pathCross : List (ℝ × ℝ) → ℝ → ℝ → Bool
  | [], _, _ => false
  | [_], _, _ => false
  | p :: q :: rest, x, y => xor (segCross p q x y) (pathCross (q :: rest) x y)

private lemma pathCross_far_left (x : ℝ) (y : ℝ) :
    ∀ {ps : List (ℝ × ℝ)}, (∀ p ∈ ps, x ≤ p.1) → pathCross ps x y = false
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: rest, h => by
    have hp : x ≤ p.1 := h p (by simp)
    have hseg : segCross p q x y = false := by
      simp [segCross, not_lt.mpr hp]
    rw [pathCross, hseg, Bool.false_xor]
    exact pathCross_far_left x y (fun z hz => h z (by simp [hz]))

private lemma pathCross_far_right {U : Set (ℝ × ℝ)} (x y : ℝ) :
    ∀ {ps : List (ℝ × ℝ)} {M m : ℝ × ℝ},
      IsAxisPath U ps → ps.head? = some M → ps.getLast? = some m →
      (∀ p ∈ ps, p.1 < x) →
      pathCross ps x y = xor (decide (M.2 < y)) (decide (m.2 < y))
  | [], _, _, h, _, _, _ => False.elim h
  | [p], M, m, _, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    simp [pathCross]
  | p :: q :: rest, M, m, ⟨hstep, _, hrest⟩, hhead, hlast, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rcases hhead with rfl
    have hlast' : (q :: rest).getLast? = some m := by
      simpa [List.getLast?_cons_cons] using hlast
    have hx' : ∀ z ∈ q :: rest, z.1 < x := fun z hz => hx z (by simp [hz])
    have ih := pathCross_far_right x y hrest rfl hlast' hx'
    have hpx : p.1 < x := hx p (by simp)
    have hseg : segCross p q x y = xor (decide (p.2 < y)) (decide (q.2 < y)) := by
      rcases hstep with h1 | h2
      · rw [segCross, h1]
        have hqx : q.1 < x := h1 ▸ hpx
        simp [hqx]
      · simp [segCross, h2]
    rw [pathCross, hseg, ih]
    cases decide (p.2 < y) <;> cases decide (q.2 < y) <;> cases decide (m.2 < y) <;> rfl

private lemma pathCross_horiz_eq {U : Set (ℝ × ℝ)} (x₁ x₂ y : ℝ) :
    ∀ {ps : List (ℝ × ℝ)},
      IsAxisPath U ps →
      (∀ z ∈ pathPoints ps, z.2 = y → ¬ (min x₁ x₂ ≤ z.1 ∧ z.1 ≤ max x₁ x₂)) →
      pathCross ps x₁ y = pathCross ps x₂ y
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p :: q :: rest, ⟨hstep, _, hrest⟩, hdisj => by
    have hdisj' : ∀ z ∈ pathPoints (q :: rest), z.2 = y →
        ¬ (min x₁ x₂ ≤ z.1 ∧ z.1 ≤ max x₁ x₂) :=
      fun z hz => hdisj z (Or.inr hz)
    have ih := pathCross_horiz_eq x₁ x₂ y hrest hdisj'
    have hseg : segCross p q x₁ y = segCross p q x₂ y := by
      rcases hstep with h1 | h2
      · by_cases hbt : (p.2 < y) != (q.2 < y)
        · have hy_mem : min p.2 q.2 ≤ y ∧ y ≤ max p.2 q.2 := by
            rcases lt_or_ge p.2 y with hp | hp <;> rcases lt_or_ge q.2 y with hq | hq
            · simp [hp, hq] at hbt
            · exact ⟨min_le_of_left_le hp.le, le_max_of_le_right hq⟩
            · exact ⟨min_le_of_right_le hq.le, le_max_of_le_left hp⟩
            · simp [not_lt.mpr hp, not_lt.mpr hq] at hbt
          have hmem_seg : (p.1, y) ∈ segPoints p q :=
            Or.inl ⟨h1, rfl, hy_mem.1, hy_mem.2⟩
          have hnot := hdisj (p.1, y) (Or.inl hmem_seg) rfl
          have hiff : q.1 < x₁ ↔ q.1 < x₂ := by
            rw [← h1]
            rcases le_total x₁ x₂ with hle | hle
            · rw [min_eq_left hle, max_eq_right hle] at hnot
              constructor <;> intro hlt <;> by_contra hneg <;> apply hnot <;>
                exact ⟨by linarith, by linarith⟩
            · rw [min_eq_right hle, max_eq_left hle] at hnot
              constructor <;> intro hlt <;> by_contra hneg <;> apply hnot <;>
                exact ⟨by linarith, by linarith⟩
          simp [segCross, h1, hbt, hiff]
        · simp [segCross, h1, hbt]
      · simp [segCross, h2]
    rw [pathCross, pathCross, hseg, ih]

private lemma segCross_vert_box (a b y₁ y₂ : ℝ) (hy12 : y₁ < y₂)
    (ha1 : a ≠ y₁) (ha2 : a ≠ y₂) (hb1 : b ≠ y₁) (hb2 : b ≠ y₂) :
    xor ((decide (a < y₁)) != (decide (b < y₁))) ((decide (a < y₂)) != (decide (b < y₂))) =
      xor (decide (y₁ < a ∧ a < y₂)) (decide (y₁ < b ∧ b < y₂)) := by
  have f : ∀ u : ℝ, u ≠ y₁ → u ≠ y₂ →
      xor (decide (u < y₁)) (decide (u < y₂)) = decide (y₁ < u ∧ u < y₂) := by
    intro u hu1 hu2
    rcases lt_or_gt_of_ne hu1 with h1 | h1 <;> rcases lt_or_gt_of_ne hu2 with h2 | h2
    · have hnu : ¬ y₁ < u := not_lt.mpr h1.le
      simp [h1, h2, hnu]
    · exfalso; linarith
    · have hnu : ¬ u < y₁ := not_lt.mpr h1.le
      simp [h1, h2, hnu]
    · have hnu1 : ¬ u < y₁ := not_lt.mpr h1.le
      have hnu2 : ¬ u < y₂ := not_lt.mpr h2.le
      simp [h1, hnu1, hnu2]
  rw [← f a ha1 ha2, ← f b hb1 hb2]
  cases decide (a < y₁) <;> cases decide (a < y₂) <;>
    cases decide (b < y₁) <;> cases decide (b < y₂) <;> rfl

private lemma pathCross_vert_eq {U : Set (ℝ × ℝ)} (x y₁ y₂ : ℝ) (hy12 : y₁ < y₂) :
    ∀ {ps : List (ℝ × ℝ)} {M m : ℝ × ℝ},
      IsAxisPath U ps → ps.head? = some M → ps.getLast? = some m →
      y₂ < M.2 → m.2 < y₁ →
      (∀ p ∈ ps, p.2 ≠ y₁ ∧ p.2 ≠ y₂) →
      (∀ z ∈ pathPoints ps, z.1 = x → ¬ (y₁ ≤ z.2 ∧ z.2 ≤ y₂)) →
      pathCross ps x y₁ = pathCross ps x y₂ := by
  intro ps M m hpath hhead hlast hM hm havoid hdisj
  let inBox : ℝ × ℝ → Bool := fun p => decide (p.1 < x ∧ y₁ < p.2 ∧ p.2 < y₂)
  have htel : ∀ {qs : List (ℝ × ℝ)} {a b : ℝ × ℝ},
      IsAxisPath U qs → qs.head? = some a → qs.getLast? = some b →
      (∀ p ∈ qs, p.2 ≠ y₁ ∧ p.2 ≠ y₂) →
      (∀ z ∈ pathPoints qs, z.1 = x → ¬ (y₁ ≤ z.2 ∧ z.2 ≤ y₂)) →
      xor (pathCross qs x y₁) (pathCross qs x y₂) = xor (inBox a) (inBox b) := by
    intro qs
    induction qs with
    | nil => intro _ _ h; exact False.elim h
    | cons p rest ih =>
      intro a b hqs hq_head hq_last hq_avoid hq_disj
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hq_head
        simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
        subst hq_head; subst hq_last
        simp [pathCross]
      | cons q rest' =>
        simp only [List.head?_cons, Option.some.injEq] at hq_head
        rcases hq_head with rfl
        have hq_last' : (q :: rest').getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hq_last
        rcases hqs with ⟨hstep, _, hrest⟩
        have hih := ih hrest rfl hq_last'
          (fun z hz => hq_avoid z (by simp [hz]))
          (fun z hz => hq_disj z (Or.inr hz))
        have hp_av := hq_avoid p (by simp)
        have hq_av := hq_avoid q (by simp)
        have hstep_xor :
            xor (segCross p q x y₁) (segCross p q x y₂) = xor (inBox p) (inBox q) := by
          rcases hstep with h1 | h2
          · by_cases hpx : p.1 < x
            · have hqx : q.1 < x := h1 ▸ hpx
              simp only [segCross, inBox, h1, hqx, decide_true, Bool.true_and, true_and]
              exact segCross_vert_box p.2 q.2 y₁ y₂ hy12 hp_av.1 hp_av.2 hq_av.1 hq_av.2
            · have hqx : ¬ q.1 < x := h1 ▸ hpx
              simp [segCross, inBox, h1, hqx]
          · have hseg1 : segCross p q x y₁ = false := by
              simp [segCross, h2]
            have hseg2 : segCross p q x y₂ = false := by
              simp [segCross, h2]
            rw [hseg1, hseg2, Bool.false_xor]
            by_cases hy_in : y₁ < p.2 ∧ p.2 < y₂
            · have hnot := hq_disj (x, p.2)
              have hmem_seg : ¬ (min p.1 q.1 ≤ x ∧ x ≤ max p.1 q.1) := by
                intro hmx
                exact hnot (Or.inl (Or.inr ⟨h2, rfl, hmx.1, hmx.2⟩)) rfl ⟨hy_in.1.le, hy_in.2.le⟩
              have hiff : p.1 < x ↔ q.1 < x := by
                rcases le_total p.1 q.1 with hpq | hqp
                · rw [min_eq_left hpq, max_eq_right hpq] at hmem_seg
                  constructor <;> intro hlt <;> by_contra hneg <;> apply hmem_seg <;>
                    exact ⟨by linarith, by linarith⟩
                · rw [min_eq_right hqp, max_eq_left hqp] at hmem_seg
                  constructor <;> intro hlt <;> by_contra hneg <;> apply hmem_seg <;>
                    exact ⟨by linarith, by linarith⟩
              dsimp only [inBox]
              rw [← h2]
              simp only [hy_in, and_true, hiff, Bool.xor_self]
            · dsimp only [inBox]
              rw [← h2]
              simp only [hy_in, and_false, decide_false, Bool.xor_false]
        rw [pathCross, pathCross]
        have hassoc :
            xor (xor (segCross p q x y₁) (pathCross (q :: rest') x y₁))
                (xor (segCross p q x y₂) (pathCross (q :: rest') x y₂)) =
              xor (xor (segCross p q x y₁) (segCross p q x y₂))
                (xor (pathCross (q :: rest') x y₁) (pathCross (q :: rest') x y₂)) := by
          cases segCross p q x y₁ <;> cases pathCross (q :: rest') x y₁ <;>
            cases segCross p q x y₂ <;> cases pathCross (q :: rest') x y₂ <;> rfl
        rw [hassoc, hstep_xor, hih]
        cases inBox p <;> cases inBox q <;> cases inBox b <;> rfl
  have hres := htel hpath hhead hlast havoid hdisj
  have hM_box : inBox M = false := by simp [inBox, not_lt.mpr hM.le]
  have hm_box : inBox m = false := by simp [inBox, not_lt.mpr hm.le]
  rw [hM_box, hm_box] at hres
  cases h1 : pathCross ps x y₁ <;> cases h2 : pathCross ps x y₂ <;> simp_all

private lemma isAxisPath_pathPoints_subset {U : Set (ℝ × ℝ)} :
    ∀ {ps : List (ℝ × ℝ)}, IsAxisPath U ps → pathPoints ps ⊆ U
  | [], h => False.elim h
  | [_], _ => Set.empty_subset _
  | _ :: _ :: _, ⟨_, hseg, hrest⟩ =>
    Set.union_subset hseg (isAxisPath_pathPoints_subset hrest)

private lemma axisStep_symm {p q : ℝ × ℝ} (h : AxisStep p q) : AxisStep q p :=
  h.imp Eq.symm Eq.symm

private lemma segPoints_comm (p q : ℝ × ℝ) : segPoints p q = segPoints q p := by
  ext z
  constructor <;> rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · exact Or.inl ⟨h1.symm, h1 ▸ h2, min_comm p.2 q.2 ▸ h3, max_comm p.2 q.2 ▸ h4⟩
  · exact Or.inr ⟨h1.symm, h1 ▸ h2, min_comm p.1 q.1 ▸ h3, max_comm p.1 q.1 ▸ h4⟩
  · exact Or.inl ⟨h1.symm, h1 ▸ h2, min_comm q.2 p.2 ▸ h3, max_comm q.2 p.2 ▸ h4⟩
  · exact Or.inr ⟨h1.symm, h1 ▸ h2, min_comm q.1 p.1 ▸ h3, max_comm q.1 p.1 ▸ h4⟩

private lemma pathCross_ball_invariant {U : Set (ℝ × ℝ)}
    {ps : List (ℝ × ℝ)} {M m : ℝ × ℝ}
    (hpath : IsAxisPath U ps) (hhead : ps.head? = some M) (hlast : ps.getLast? = some m)
    {y_min y_max : ℝ} (hM : M.2 = y_max) (hm : m.2 = y_min)
    {q : ℝ × ℝ} {r : ℝ} (hr : Metric.ball q r ⊆ (pathPoints ps)ᶜ)
    {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : dist (x₁, y₁) q < r) (hy1_lo : y_min < y₁) (hy1_hi : y₁ < y_max)
    (hy1_av : y₁ ∉ ps.map Prod.snd)
    (h2 : dist (x₂, y₂) q < r) (hy2_lo : y_min < y₂) (hy2_hi : y₂ < y_max)
    (hy2_av : y₂ ∉ ps.map Prod.snd) :
    pathCross ps x₁ y₁ = pathCross ps x₂ y₂ := by
  have hx1_q : |x₁ - q.1| < r := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_left (dist x₁ q.1) (dist y₁ q.2)) h1
  have hy1_q : |y₁ - q.2| < r := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_right (dist x₁ q.1) (dist y₁ q.2)) h1
  have hx2_q : |x₂ - q.1| < r := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_left (dist x₂ q.1) (dist y₂ q.2)) h2
  have hy2_q : |y₂ - q.2| < r := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_right (dist x₂ q.1) (dist y₂ q.2)) h2
  have hhoriz : pathCross ps x₁ y₁ = pathCross ps x₂ y₁ := by
    refine pathCross_horiz_eq x₁ x₂ y₁ hpath fun z hz hzy hxz => ?_
    apply hr ?_ hz
    have hzx : |z.1 - q.1| < r := by
      rcases le_total x₁ x₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hxz
        rw [abs_lt] at hx1_q hx2_q ⊢
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hle, max_eq_left hle] at hxz
        rw [abs_lt] at hx1_q hx2_q ⊢
        exact ⟨by linarith, by linarith⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hzy]
    exact max_lt hzx hy1_q
  have hvert : pathCross ps x₂ y₁ = pathCross ps x₂ y₂ := by
    have hav : ∀ p ∈ ps, p.2 ≠ y₁ ∧ p.2 ≠ y₂ := fun p hp =>
      ⟨fun h => hy1_av (List.mem_map.mpr ⟨p, hp, h⟩),
       fun h => hy2_av (List.mem_map.mpr ⟨p, hp, h⟩)⟩
    rcases lt_trichotomy y₁ y₂ with h12 | rfl | h21
    · refine pathCross_vert_eq x₂ y₁ y₂ h12 hpath hhead hlast (hM ▸ hy2_hi) (hm ▸ hy1_lo) hav ?_
      intro z hz hzx hzy
      apply hr ?_ hz
      have hzy_q : |z.2 - q.2| < r := by
        rw [abs_lt] at hy1_q hy2_q ⊢
        exact ⟨by linarith, by linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hzx]
      exact max_lt hx2_q hzy_q
    · rfl
    · refine (pathCross_vert_eq x₂ y₂ y₁ h21 hpath hhead hlast (hM ▸ hy1_hi) (hm ▸ hy2_lo)
        (fun p hp => (hav p hp).symm) ?_).symm
      intro z hz hzx hzy
      apply hr ?_ hz
      have hzy_q : |z.2 - q.2| < r := by
        rw [abs_lt] at hy1_q hy2_q ⊢
        exact ⟨by linarith, by linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hzx]
      exact max_lt hx2_q hzy_q
  exact hhoriz.trans hvert

end OMA.P_mo_330798

theorem OMA.solution : type_of% @OMA.S_mo_330798.main := by
  intro K r s hKc hKconn hr hs hKr hKs
  let A := K
  let B := OMA.P_mo_330798.shift r '' K
  let C := OMA.P_mo_330798.shift (r + s) '' K
  have hAne : A.Nonempty := hKconn.nonempty
  have hBcomp : IsCompact B := hKc.image (OMA.P_mo_330798.continuous_shift r)
  have hBconn : IsConnected B :=
    hKconn.image _ (OMA.P_mo_330798.continuous_shift r).continuousOn
  have hBne : B.Nonempty := hBconn.nonempty
  have hCcomp : IsCompact C := hKc.image (OMA.P_mo_330798.continuous_shift (r + s))
  have hCconn : IsConnected C :=
    hKconn.image _ (OMA.P_mo_330798.continuous_shift (r + s)).continuousOn
  have hCne : C.Nonempty := hCconn.nonempty
  have hAB : Disjoint A B := hKr
  have hBC : Disjoint B C := by
    rw [Set.disjoint_left]
    rintro p ⟨a, ha, rfl⟩ ⟨c, hc, hce⟩
    have hca : a = OMA.P_mo_330798.shift s c := by
      ext
      · have h1 := congrArg Prod.fst hce
        dsimp [OMA.P_mo_330798.shift] at h1 ⊢
        linarith
      · exact (congrArg Prod.snd hce).symm
    exact Set.disjoint_left.mp hKs ha ⟨c, hc, hca.symm⟩
  have hBy_comp : IsCompact (Prod.snd '' B) := hBcomp.image continuous_snd
  have hBy_ne : (Prod.snd '' B).Nonempty := hBne.image Prod.snd
  obtain ⟨y_min, ⟨m, hmB, hm_y⟩, hy_min_le⟩ := hBy_comp.exists_isLeast hBy_ne
  obtain ⟨y_max, ⟨M, hMB, hM_y⟩, hle_y_max⟩ := hBy_comp.exists_isGreatest hBy_ne
  have hy_strip_B : ∀ b ∈ B, y_min ≤ b.2 ∧ b.2 ≤ y_max := fun b hb =>
    ⟨hy_min_le ⟨b, hb, rfl⟩, hle_y_max ⟨b, hb, rfl⟩⟩
  have hy_strip_A : ∀ a ∈ A, y_min ≤ a.2 ∧ a.2 ≤ y_max := fun a ha => by
    have hb := hy_strip_B (OMA.P_mo_330798.shift r a) ⟨a, ha, rfl⟩
    simpa [OMA.P_mo_330798.shift] using hb
  have hy_strip_C : ∀ c ∈ C, y_min ≤ c.2 ∧ c.2 ≤ y_max := fun c hc => by
    rcases hc with ⟨a, ha, rfl⟩
    have hb := hy_strip_B (OMA.P_mo_330798.shift r a) ⟨a, ha, rfl⟩
    simpa [OMA.P_mo_330798.shift] using hb
  by_cases hy_eq : y_min = y_max
  · have hA_snd : ∀ a ∈ A, a.2 = y_min := fun a ha => by
      have h := hy_strip_A a ha
      linarith
    have hAx_comp : IsCompact (Prod.fst '' A) := hKc.image continuous_fst
    have hAx_ne : (Prod.fst '' A).Nonempty := hAne.image Prod.fst
    have hAx_pre : IsPreconnected (Prod.fst '' A) :=
      hKconn.isPreconnected.image Prod.fst continuous_fst.continuousOn
    obtain ⟨x_min, ⟨a₀, ha₀A, ha₀_x⟩, hx_min_le⟩ := hAx_comp.exists_isLeast hAx_ne
    obtain ⟨x_max, ⟨a₁, ha₁A, ha₁_x⟩, hle_x_max⟩ := hAx_comp.exists_isGreatest hAx_ne
    have hIcc : Set.Icc x_min x_max ⊆ Prod.fst '' A :=
      hAx_pre.Icc_subset ⟨a₀, ha₀A, ha₀_x⟩ ⟨a₁, ha₁A, ha₁_x⟩
    have hgap : x_max < x_min + r := by
      by_contra hle
      push Not at hle
      have hmem : x_min + r ∈ Set.Icc x_min x_max := ⟨by linarith, hle⟩
      obtain ⟨q, hqA, hqx⟩ := hIcc hmem
      have hq_eq : q = OMA.P_mo_330798.shift r a₀ := by
        ext
        · dsimp [OMA.P_mo_330798.shift]; linarith
        · dsimp [OMA.P_mo_330798.shift]
          rw [hA_snd q hqA, hA_snd a₀ ha₀A]
      exact Set.disjoint_left.mp hAB hqA ⟨a₀, ha₀A, hq_eq.symm⟩
    rw [Set.disjoint_left]
    rintro p hpA ⟨q, hqA, hpq⟩
    have hp_le : p.1 ≤ x_max := hle_x_max ⟨p, hpA, rfl⟩
    have hq_ge : x_min ≤ q.1 := hx_min_le ⟨q, hqA, rfl⟩
    have hp_eq : p.1 = q.1 + (r + s) := (congrArg Prod.fst hpq).symm
    linarith
  · have hy_lt : y_min < y_max := lt_of_le_of_ne (hM_y ▸ (hy_strip_B M hMB).1) hy_eq
    obtain ⟨dA, hdA_pos, hdA⟩ := OMA.P_mo_330798.exists_pos_le_dist hKc hAne hBcomp hBne hAB
    obtain ⟨dC, hdC_pos, hdC⟩ := OMA.P_mo_330798.exists_pos_le_dist hCcomp hCne hBcomp hBne hBC.symm
    let δ : ℝ := min (min dA dC) (min r s) / 3
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      positivity
    have hδ_dA : 3 * δ ≤ dA := by
      have : δ * 3 ≤ min dA dC := by
        have := min_le_left (min dA dC) (min r s)
        dsimp [δ]; linarith
      exact le_trans (by linarith) (le_trans this (min_le_left dA dC))
    have hδ_dC : 3 * δ ≤ dC := by
      have : δ * 3 ≤ min dA dC := by
        have := min_le_left (min dA dC) (min r s)
        dsimp [δ]; linarith
      exact le_trans (by linarith) (le_trans this (min_le_right dA dC))
    have hδ_r : 3 * δ ≤ r := by
      have : δ * 3 ≤ min r s := by
        have := min_le_right (min dA dC) (min r s)
        dsimp [δ]; linarith
      exact le_trans (by linarith) (le_trans this (min_le_left r s))
    have hδ_s : 3 * δ ≤ s := by
      have : δ * 3 ≤ min r s := by
        have := min_le_right (min dA dC) (min r s)
        dsimp [δ]; linarith
      exact le_trans (by linarith) (le_trans this (min_le_right r s))
    let S : Set (ℝ × ℝ) := { p | y_min ≤ p.2 ∧ p.2 ≤ y_max }
    let U : Set (ℝ × ℝ) := { p | (y_min ≤ p.2 ∧ p.2 ≤ y_max) ∧ ∃ b ∈ B, dist p b < δ }
    have hU_disj_A : Disjoint U A := by
      rw [Set.disjoint_left]
      rintro p ⟨_, b, hb, hpb⟩ hpA
      have h1 : dA ≤ dist p b := hdA p hpA b hb
      linarith
    have hU_disj_C : Disjoint U C := by
      rw [Set.disjoint_left]
      rintro p ⟨_, b, hb, hpb⟩ hpC
      have h1 : dC ≤ dist p b := hdC p hpC b hb
      linarith
    let Reachable : Set (ℝ × ℝ) :=
      { u | u ∈ U ∧ ∃ ps : List (ℝ × ℝ),
        OMA.P_mo_330798.IsAxisPath U ps ∧ ps.head? = some M ∧ ps.getLast? = some u }
    have hM_U : M ∈ U := ⟨hy_strip_B M hMB, M, hMB, by simpa using hδ_pos⟩
    have hM_reach : M ∈ Reachable := ⟨hM_U, [M], hM_U, rfl, rfl⟩
    have hball_reach : ∀ b ∈ B, ∀ w ∈ U, dist w b < δ → (b ∈ Reachable ↔ w ∈ Reachable) := by
      intro b hbB w hwU hwb
      have hbU : b ∈ U := ⟨hy_strip_B b hbB, b, hbB, by simpa using hδ_pos⟩
      have hsub : ∀ p,
          p ∈ { p : ℝ × ℝ | (y_min ≤ p.2 ∧ p.2 ≤ y_max) ∧ ∃ b' ∈ ({b} : Set (ℝ × ℝ)), dist p b' < δ } →
          p ∈ U := by
        rintro p ⟨hpS, b', hb', hpb'⟩
        rw [Set.mem_singleton_iff] at hb'
        exact ⟨hpS, b, hbB, hb' ▸ hpb'⟩
      have hstep := OMA.P_mo_330798.segPoints_ball_strip b δ b w (hy_strip_B b hbB) hwU.1
        (by simpa using hδ_pos) (by simpa using hwb)
      constructor
      · rintro ⟨_, ps, hps, hhead, hlast⟩
        obtain ⟨ps', hps', hhead', hlast'⟩ := OMA.P_mo_330798.isAxisPath_snoc_two ps hps hhead hlast
          hstep.1 (hstep.2.1.trans hsub) hstep.2.2.1 (hstep.2.2.2.trans hsub)
        exact ⟨hwU, ps', hps', hhead', hlast'⟩
      · rintro ⟨_, ps, hps, hhead, hlast⟩
        have hs1 : OMA.P_mo_330798.segPoints w (w.1, b.2) ⊆ U := by
          rw [OMA.P_mo_330798.segPoints_comm]
          exact hstep.2.2.2.trans hsub
        have hs2 : OMA.P_mo_330798.segPoints (w.1, b.2) b ⊆ U := by
          rw [OMA.P_mo_330798.segPoints_comm]
          exact hstep.2.1.trans hsub
        obtain ⟨ps', hps', hhead', hlast'⟩ := OMA.P_mo_330798.isAxisPath_snoc_two ps hps hhead hlast
          (OMA.P_mo_330798.axisStep_symm hstep.2.2.1) hs1
          (OMA.P_mo_330798.axisStep_symm hstep.1) hs2
        exact ⟨hbU, ps', hps', hhead', hlast'⟩
    let V₁ : Set (ℝ × ℝ) := ⋃ b ∈ B ∩ Reachable, Metric.ball b δ
    let V₂ : Set (ℝ × ℝ) := ⋃ b ∈ B \ Reachable, Metric.ball b δ
    have hV₁_open : IsOpen V₁ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hV₂_open : IsOpen V₂ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hB_cov : B ⊆ V₁ ∪ V₂ := by
      intro b hbB
      by_cases hbr : b ∈ Reachable
      · exact Or.inl (Set.mem_biUnion ⟨hbB, hbr⟩ (Metric.mem_ball_self hδ_pos))
      · exact Or.inr (Set.mem_biUnion ⟨hbB, hbr⟩ (Metric.mem_ball_self hδ_pos))
    have hB_disj : B ∩ (V₁ ∩ V₂) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨hbB, hb1, hb2⟩
      rw [Set.mem_iUnion₂] at hb1 hb2
      rcases hb1 with ⟨b₁, ⟨hb₁B, hb₁R⟩, hbb₁⟩
      rcases hb2 with ⟨b₂, ⟨hb₂B, hb₂R⟩, hbb₂⟩
      have hbU : b ∈ U := ⟨hy_strip_B b hbB, b, hbB, by simpa using hδ_pos⟩
      have hbr1 : b ∈ Reachable := (hball_reach b₁ hb₁B b hbU (Metric.mem_ball.mp hbb₁)).mp hb₁R
      have hbr2 : b ∈ Reachable ↔ False := by
        have := hball_reach b₂ hb₂B b hbU (Metric.mem_ball.mp hbb₂)
        tauto
      exact hbr2.mp hbr1
    have hBV₁ : (B ∩ V₁).Nonempty := ⟨M, hMB, Set.mem_biUnion ⟨hMB, hM_reach⟩ (Metric.mem_ball_self hδ_pos)⟩
    have hm_not_V₂ : m ∉ V₂ := by
      intro hmV₂
      obtain ⟨z, hz⟩ := hBconn.isPreconnected V₁ V₂ hV₁_open hV₂_open hB_cov hBV₁ ⟨m, hmB, hmV₂⟩
      have hempty := hB_disj
      rw [Set.eq_empty_iff_forall_notMem] at hempty
      exact hempty z hz
    have hm_reach : m ∈ Reachable := by
      by_contra hnr
      exact hm_not_V₂ (Set.mem_biUnion ⟨hmB, hnr⟩ (Metric.mem_ball_self hδ_pos))
    obtain ⟨_, ps, hpath, hhead, hlast⟩ := hm_reach
    let P := OMA.P_mo_330798.pathPoints ps
    have hP_closed : IsClosed P := OMA.P_mo_330798.isClosed_pathPoints ps
    have hP_sub_U : P ⊆ U := OMA.P_mo_330798.isAxisPath_pathPoints_subset hpath
    have hA_sub_SP : A ⊆ S \ P := fun a ha =>
      ⟨hy_strip_A a ha, fun haP => Set.disjoint_left.mp hU_disj_A (hP_sub_U haP) ha⟩
    have hC_sub_SP : C ⊆ S \ P := fun c hc =>
      ⟨hy_strip_C c hc, fun hcP => Set.disjoint_left.mp hU_disj_C (hP_sub_U hcP) hc⟩
    let ys : List ℝ := ps.map Prod.snd
    let W (b : Bool) : Set (ℝ × ℝ) :=
      ⋃ (q ∈ S \ P) (rq : ℝ) (_ : 0 < rq) (_ : Metric.ball q rq ⊆ Pᶜ)
        (_ : ∃ x y, dist (x, y) q < rq ∧ y_min < y ∧ y < y_max ∧ y ∉ ys ∧
          OMA.P_mo_330798.pathCross ps x y = b),
        Metric.ball q (rq / 2)
    have hW_open : ∀ b, IsOpen (W b) := fun b =>
      isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hSP_cov : S \ P ⊆ W false ∪ W true := by
      intro q ⟨hqS, hqnP⟩
      have hnhds : Pᶜ ∈ nhds q := hP_closed.isOpen_compl.mem_nhds hqnP
      obtain ⟨rq, hrq_pos, hrq_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      have hlo_lt_hi : max y_min (q.2 - rq) < min y_max (q.2 + rq) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨hy_lt, by linarith [hqS.2]⟩, ⟨by linarith [hqS.1], by linarith⟩⟩
      obtain ⟨y, hy_lo, hy_hi, hy_av⟩ :=
        OMA.P_mo_330798.exists_mem_Ioo_notMem ys (max y_min (q.2 - rq)) (min y_max (q.2 + rq)) hlo_lt_hi
      have hy_lo' : y_min < y := lt_of_le_of_lt (le_max_left _ _) hy_lo
      have hy_hi' : y < y_max := lt_of_lt_of_le hy_hi (min_le_left _ _)
      have hy_q : |y - q.2| < rq := by
        rw [abs_lt]
        exact ⟨by linarith [le_max_right y_min (q.2 - rq)],
               by linarith [min_le_right y_max (q.2 + rq)]⟩
      have hdist : dist (q.1, y) q < rq := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt hrq_pos hy_q
      let b := OMA.P_mo_330798.pathCross ps q.1 y
      have hmem : q ∈ W b := by
        refine Set.mem_biUnion ⟨hqS, hqnP⟩ ?_
        refine Set.mem_iUnion₂.mpr ⟨rq, hrq_pos, ?_⟩
        refine Set.mem_iUnion₂.mpr ⟨hrq_sub, ⟨q.1, y, hdist, hy_lo', hy_hi', hy_av, rfl⟩, ?_⟩
        exact Metric.mem_ball_self (by linarith)
      cases hb : b
      · rw [hb] at hmem; exact Or.inl hmem
      · rw [hb] at hmem; exact Or.inr hmem
    have hS_disj : (S \ P) ∩ (W false ∩ W true) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨hzS, _⟩, hzF, hzT⟩
      simp only [W, Set.mem_iUnion] at hzF hzT
      rcases hzF with ⟨q₁, _, r₁, hr₁, hsub₁, ⟨x₁, y₁, hd₁, hy₁lo, hy₁hi, hy₁av, hb₁⟩, hzq₁⟩
      rcases hzT with ⟨q₂, _, r₂, hr₂, hsub₂, ⟨x₂, y₂, hd₂, hy₂lo, hy₂hi, hy₂av, hb₂⟩, hzq₂⟩
      let ρ := min (r₁ / 2) (r₂ / 2)
      have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
      have hlo_lt_hi : max y_min (z.2 - ρ) < min y_max (z.2 + ρ) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨hy_lt, by linarith [hzS.2]⟩, ⟨by linarith [hzS.1], by linarith⟩⟩
      obtain ⟨y', hy'_lo, hy'_hi, hy'_av⟩ :=
        OMA.P_mo_330798.exists_mem_Ioo_notMem ys (max y_min (z.2 - ρ)) (min y_max (z.2 + ρ)) hlo_lt_hi
      have hy'_lo' : y_min < y' := lt_of_le_of_lt (le_max_left _ _) hy'_lo
      have hy'_hi' : y' < y_max := lt_of_lt_of_le hy'_hi (min_le_left _ _)
      have hy'_z : dist (z.1, y') z < ρ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        have h1 : |y' - z.2| < ρ := by
          rw [abs_lt]
          exact ⟨by linarith [le_max_right y_min (z.2 - ρ)],
                 by linarith [min_le_right y_max (z.2 + ρ)]⟩
        exact max_lt hρ_pos h1
      have hd1' : dist (z.1, y') q₁ < r₁ := by
        have htri := dist_triangle (z.1, y') z q₁
        have hz_q1 := Metric.mem_ball.mp hzq₁
        have hρ_le : ρ ≤ r₁ / 2 := min_le_left _ _
        linarith
      have hd2' : dist (z.1, y') q₂ < r₂ := by
        have htri := dist_triangle (z.1, y') z q₂
        have hz_q2 := Metric.mem_ball.mp hzq₂
        have hρ_le : ρ ≤ r₂ / 2 := min_le_right _ _
        linarith
      have heq1 : OMA.P_mo_330798.pathCross ps z.1 y' = false := by
        rw [← hb₁]
        exact OMA.P_mo_330798.pathCross_ball_invariant hpath hhead hlast hM_y hm_y hsub₁
          hd1' hy'_lo' hy'_hi' hy'_av hd₁ hy₁lo hy₁hi hy₁av
      have heq2 : OMA.P_mo_330798.pathCross ps z.1 y' = true := by
        rw [← hb₂]
        exact OMA.P_mo_330798.pathCross_ball_invariant hpath hhead hlast hM_y hm_y hsub₂
          hd2' hy'_lo' hy'_hi' hy'_av hd₂ hy₂lo hy₂hi hy₂av
      exact Bool.false_ne_true (heq1.symm.trans heq2)
    have hAx_comp : IsCompact (Prod.fst '' A) := hKc.image continuous_fst
    obtain ⟨xA_min, ⟨pA, hpAA, hpA_x⟩, hxA_min⟩ := hAx_comp.exists_isLeast (hAne.image Prod.fst)
    have hpA_left : ∀ p ∈ ps, pA.1 + δ < p.1 := by
      intro p hp
      have hpU : p ∈ U := OMA.P_mo_330798.isAxisPath_mem_U hpath hp
      obtain ⟨_, b, ⟨a, haA, rfl⟩, hpb⟩ := hpU
      have ha_ge : pA.1 ≤ a.1 := by
        have := hxA_min ⟨a, haA, rfl⟩
        linarith
      have hpx : |p.1 - (a.1 + r)| < δ := by
        rw [← Real.dist_eq]
        exact lt_of_le_of_lt (le_max_left _ _) hpb
      rw [abs_lt] at hpx
      linarith
    have hpA_W : pA ∈ W false := by
      have hpA_SP : pA ∈ S \ P := hA_sub_SP hpAA
      obtain ⟨rA, hrA_pos, hrA_sub⟩ := Metric.mem_nhds_iff.mp (hP_closed.isOpen_compl.mem_nhds hpA_SP.2)
      let rA' := min rA δ
      have hrA'_pos : 0 < rA' := lt_min hrA_pos hδ_pos
      have hrA'_sub : Metric.ball pA rA' ⊆ Pᶜ :=
        (Metric.ball_subset_ball (min_le_left _ _)).trans hrA_sub
      have hlo_lt_hi : max y_min (pA.2 - rA') < min y_max (pA.2 + rA') := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨hy_lt, by linarith [hpA_SP.1.2]⟩, ⟨by linarith [hpA_SP.1.1], by linarith⟩⟩
      obtain ⟨y, hy_lo, hy_hi, hy_av⟩ :=
        OMA.P_mo_330798.exists_mem_Ioo_notMem ys (max y_min (pA.2 - rA')) (min y_max (pA.2 + rA')) hlo_lt_hi
      have hy_lo' : y_min < y := lt_of_le_of_lt (le_max_left _ _) hy_lo
      have hy_hi' : y < y_max := lt_of_lt_of_le hy_hi (min_le_left _ _)
      have hdist : dist (pA.1, y) pA < rA' := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        have hy_q : |y - pA.2| < rA' := by
          rw [abs_lt]
          exact ⟨by linarith [le_max_right y_min (pA.2 - rA')],
                 by linarith [min_le_right y_max (pA.2 + rA')]⟩
        exact max_lt hrA'_pos hy_q
      have hcross : OMA.P_mo_330798.pathCross ps pA.1 y = false :=
        OMA.P_mo_330798.pathCross_far_left pA.1 y (fun p hp => by linarith [hpA_left p hp])
      refine Set.mem_biUnion hpA_SP ?_
      refine Set.mem_iUnion₂.mpr ⟨rA', hrA'_pos, ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨hrA'_sub, ⟨pA.1, y, hdist, hy_lo', hy_hi', hy_av, hcross⟩, ?_⟩
      exact Metric.mem_ball_self (by linarith)
    have hCx_comp : IsCompact (Prod.fst '' C) := hCcomp.image continuous_fst
    obtain ⟨xC_max, ⟨pC, hpCC, hpC_x⟩, hxC_max⟩ := hCx_comp.exists_isGreatest (hCne.image Prod.fst)
    have hpC_right : ∀ p ∈ ps, p.1 < pC.1 := by
      intro p hp
      have hpU : p ∈ U := OMA.P_mo_330798.isAxisPath_mem_U hpath hp
      obtain ⟨_, b, ⟨a, haA, rfl⟩, hpb⟩ := hpU
      have hcC : OMA.P_mo_330798.shift (r + s) a ∈ C := ⟨a, haA, rfl⟩
      have hc_le : a.1 + (r + s) ≤ pC.1 := by
        have := hxC_max ⟨OMA.P_mo_330798.shift (r + s) a, hcC, rfl⟩
        dsimp [OMA.P_mo_330798.shift] at this
        linarith
      have hpx : |p.1 - (a.1 + r)| < δ := by
        rw [← Real.dist_eq]
        exact lt_of_le_of_lt (le_max_left _ _) hpb
      rw [abs_lt] at hpx
      linarith
    have hpC_W : pC ∈ W true := by
      have hpC_SP : pC ∈ S \ P := hC_sub_SP hpCC
      obtain ⟨rC, hrC_pos, hrC_sub⟩ := Metric.mem_nhds_iff.mp (hP_closed.isOpen_compl.mem_nhds hpC_SP.2)
      have hlo_lt_hi : max y_min (pC.2 - rC) < min y_max (pC.2 + rC) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨hy_lt, by linarith [hpC_SP.1.2]⟩, ⟨by linarith [hpC_SP.1.1], by linarith⟩⟩
      obtain ⟨y, hy_lo, hy_hi, hy_av⟩ :=
        OMA.P_mo_330798.exists_mem_Ioo_notMem ys (max y_min (pC.2 - rC)) (min y_max (pC.2 + rC)) hlo_lt_hi
      have hy_lo' : y_min < y := lt_of_le_of_lt (le_max_left _ _) hy_lo
      have hy_hi' : y < y_max := lt_of_lt_of_le hy_hi (min_le_left _ _)
      have hdist : dist (pC.1, y) pC < rC := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        have hy_q : |y - pC.2| < rC := by
          rw [abs_lt]
          exact ⟨by linarith [le_max_right y_min (pC.2 - rC)],
                 by linarith [min_le_right y_max (pC.2 + rC)]⟩
        exact max_lt hrC_pos hy_q
      have hcross : OMA.P_mo_330798.pathCross ps pC.1 y = true := by
        rw [OMA.P_mo_330798.pathCross_far_right pC.1 y hpath hhead hlast hpC_right, hM_y, hm_y]
        have h1 : ¬ y_max < y := not_lt.mpr hy_hi'.le
        have h2 : y_min < y := hy_lo'
        simp [h1, h2]
      refine Set.mem_biUnion hpC_SP ?_
      refine Set.mem_iUnion₂.mpr ⟨rC, hrC_pos, ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨hrC_sub, ⟨pC.1, y, hdist, hy_lo', hy_hi', hy_av, hcross⟩, ?_⟩
      exact Metric.mem_ball_self (by linarith)
    have hA_not_Wt : ∀ z ∈ A, z ∉ W true := by
      intro z hzA hzWt
      obtain ⟨w, hwA, hw⟩ := hKconn.isPreconnected (W false) (W true) (hW_open false) (hW_open true)
        (hA_sub_SP.trans hSP_cov) ⟨pA, hpAA, hpA_W⟩ ⟨z, hzA, hzWt⟩
      have hempty := hS_disj
      rw [Set.eq_empty_iff_forall_notMem] at hempty
      exact hempty w ⟨hA_sub_SP hwA, hw⟩
    have hC_not_Wf : ∀ z ∈ C, z ∉ W false := by
      intro z hzC hzWf
      obtain ⟨w, hwC, hw⟩ := hCconn.isPreconnected (W false) (W true) (hW_open false) (hW_open true)
        (hC_sub_SP.trans hSP_cov) ⟨z, hzC, hzWf⟩ ⟨pC, hpCC, hpC_W⟩
      have hempty := hS_disj
      rw [Set.eq_empty_iff_forall_notMem] at hempty
      exact hempty w ⟨hC_sub_SP hwC, hw⟩
    rw [Set.disjoint_left]
    intro z hzA hzC
    rcases hSP_cov (hA_sub_SP hzA) with hzWf | hzWt
    · exact hC_not_Wf z hzC hzWf
    · exact hA_not_Wt z hzA hzWt
