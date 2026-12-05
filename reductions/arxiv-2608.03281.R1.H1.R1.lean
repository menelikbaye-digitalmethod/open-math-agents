import OMAReductions.R_arxiv_2608_03281_R1

/-!
Reduction of the step arxiv-2608.03281.R1.H1 (first half of Conjecture 1.1 of Pak and Soskin,
On the largest Littlewood-Richardson coefficient, arXiv:2608.03281).

The step says: for `16 ≤ n`, every maximizer `(a, b, c)` has `a ≤ b`, `b ≤ c`, and `b \ a`
consists of corners of `b`.

Proved here, with no hypothesis:
* `label_le_row`: in a Littlewood-Richardson tableau the label of a box is at most its row index;
* `content_le_of_lr_ne_zero`: if `lr a b c ≠ 0` then the content `b` is contained in the outer
  shape `c`;
* `lr_bot_self_ne_zero`: `lr ⊥ c c ≠ 0` (the filling of `c` by row indices), so the maximum is
  positive and every maximizer has `lr a b c ≠ 0`;
* `lr_bot_le_one`: a straight shape has at most one Littlewood-Richardson tableau;
* `exists_two_le_lr`: for `6 ≤ n` the maximum is at least `2` (two tableaux of shape
  `(n-3, 2, 1) / (2, 1)` and content `(n-4, 1)`);
* `ne_bot_of_isMaximizer`: for `6 ≤ n` no maximizer has `a = ⊥`.
These give the middle conjunct `b ≤ c` of the step, and they close the case `a = ⊥`, where the
conclusion of the step is false. The case `a = b` of the corner condition is immediate.

Left as hypotheses (both open):
* `H1`: every maximizer is nested, `a ≤ b`;
* `H2`: for a maximizer with `a ≠ ⊥` and `a < b`, `b \ a` consists of corners of `b`.
-/

namespace OMA.R_arxiv_2608_03281_R1_H1_R1

open OMA.S_arxiv_2608_03281

/-- Nesting: for `16 ≤ n`, every maximizer `(a, b, c)` has `a ≤ b`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c → a ≤ b

/-- Corners: for `16 ≤ n`, in every maximizer `(a, b, c)` with `a` not empty and strictly
inside `b`, the boxes of `b` outside `a` are corners of `b`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c → a ≠ ⊥ → a < b →
    RemovesOnlyCorners a b

/-- A box in row `i` of a Young diagram forces at least `i + 1` boxes. -/
theorem row_lt_card {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) : i < μ.card := by
  have hsub : (Finset.range (i + 1)).image (fun k : ℕ => (k, j)) ⊆ μ.cells := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact (YoungDiagram.mem_cells _).mpr
      (μ.up_left_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) le_rfl h)
  have hcard : ((Finset.range (i + 1)).image (fun k : ℕ => (k, j))).card = i + 1 := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1), Finset.card_range]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact Nat.lt_of_succ_le hle

/-- In a Littlewood-Richardson tableau, a box with label `v` lies in a row of index at least `v`. -/
theorem label_le_row {a b c : YoungDiagram} {T : Filling c a}
    (hT : IsLittlewoodRichardsonTableau b T) (v : ℕ) :
    ∀ x : SkewBox c a, (T x).val = v → v ≤ x.val.1 := by
  classical
  obtain ⟨hrow, -, -, hlat⟩ := hT
  induction v with
  | zero => exact fun x _ => Nat.zero_le _
  | succ i ih =>
    intro x hx
    have hi : i + 1 < c.card := by
      have h0 := (T x).isLt
      omega
    have hpos : 0 < prefixCount T x (i + 1) := by
      unfold prefixCount
      exact Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, le_rfl⟩, hx⟩⟩
    have hpos' : 0 < prefixCount T x i := lt_of_lt_of_le hpos (hlat x i hi)
    unfold prefixCount at hpos'
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos'
    obtain ⟨-, hpre, hyv⟩ := Finset.mem_filter.mp hy
    rcases hpre with hlt | ⟨heq, hcol⟩
    · have h1 := ih y hyv
      omega
    · exfalso
      rcases Nat.eq_or_lt_of_le hcol with hc | hc
      · have hxy : x = y := Subtype.ext (Prod.ext heq.symm hc)
        rw [hxy] at hx
        omega
      · have h2 : (T x).val ≤ (T y).val := Fin.le_def.mp (hrow x y heq.symm hc)
        omega

/-- The content of a Littlewood-Richardson tableau is contained in its outer shape. -/
theorem content_le_of_tableau {a b c : YoungDiagram} {T : Filling c a}
    (hT : IsLittlewoodRichardsonTableau b T) (hcard : b.card ≤ c.card) : b ≤ c := by
  have hlab := label_le_row hT
  obtain ⟨-, hcol, hcont, -⟩ := hT
  refine SetLike.le_def.mpr ?_
  rintro ⟨i, j⟩ hx
  have hi : i < c.card := lt_of_lt_of_le (row_lt_card hx) hcard
  have key : ∀ s : Finset (SkewBox c a), (∀ x ∈ s, T x = ⟨i, hi⟩) → s.card ≤ c.rowLen i := by
    intro s hs
    rw [← Finset.card_range (c.rowLen i)]
    refine Finset.card_le_card_of_injOn (fun x => x.val.2) ?_ ?_
    · intro x hx0
      have hxs : x ∈ s := hx0
      have hmem : (x.val.1, x.val.2) ∈ c :=
        (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
      have hrow : i ≤ x.val.1 := hlab i x (congrArg Fin.val (hs x hxs))
      have h2 : (i, x.val.2) ∈ c := c.up_left_mem hrow le_rfl hmem
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp h2))
    · intro x hx0 y hy0 hxy
      have hxs : x ∈ s := hx0
      have hys : y ∈ s := hy0
      have hxy' : x.val.2 = y.val.2 := hxy
      rcases Nat.lt_trichotomy x.val.1 y.val.1 with h | h | h
      · have h4 := hcol x y hxy' h
        rw [hs x hxs, hs y hys] at h4
        exact absurd h4 (lt_irrefl _)
      · exact Subtype.ext (Prod.ext h hxy')
      · have h4 := hcol y x hxy'.symm h
        rw [hs x hxs, hs y hys] at h4
        exact absurd h4 (lt_irrefl _)
  have hlen : b.rowLen i ≤ c.rowLen i :=
    (hcont ⟨i, hi⟩).symm.le.trans (key _ (fun x hx0 => (Finset.mem_filter.mp hx0).2))
  exact YoungDiagram.mem_iff_lt_rowLen.mpr
    (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hx) hlen)

/-- A nonzero Littlewood-Richardson coefficient `lr a b c` forces `b ≤ c`. -/
theorem content_le_of_lr_ne_zero {a b c : YoungDiagram} (h : lr a b c ≠ 0) : b ≤ c := by
  classical
  unfold lr at h
  split_ifs at h with hc
  · obtain ⟨T, hT⟩ := Finset.card_ne_zero.mp h
    exact content_le_of_tableau (Finset.mem_filter.mp hT).2 (by have := hc.2; omega)
  · exact absurd rfl h

/-- Counting through a map of cells: an injection on cells from `s` into `t`. -/
theorem card_le_of_cell_map {c a : YoungDiagram} (s t : Finset (SkewBox c a))
    (f : ℕ × ℕ → ℕ × ℕ) (hmaps : ∀ x ∈ s, ∃ y ∈ t, y.val = f x.val)
    (hinj : ∀ x ∈ s, ∀ x' ∈ s, f x.val = f x'.val → x = x') : s.card ≤ t.card := by
  calc s.card = (s.image fun x => f x.val).card :=
        (Finset.card_image_of_injOn (fun x hx x' hx' h => hinj x hx x' hx' h)).symm
    _ ≤ (t.image Subtype.val).card := Finset.card_le_card (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, hy, hyx⟩ := hmaps x hx
        exact Finset.mem_image.mpr ⟨y, hy, hyx⟩)
    _ ≤ t.card := Finset.card_image_le

/-- The filling of a straight shape `c` by row indices is a Littlewood-Richardson tableau of
content `c`, so `lr ⊥ c c` is not zero. -/
theorem lr_bot_self_ne_zero (c : YoungDiagram) : lr ⊥ c c ≠ 0 := by
  classical
  have hmem' : ∀ x : SkewBox c ⊥, x.val ∈ c := fun x =>
    (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
  have hmem : ∀ x : SkewBox c ⊥, (x.val.1, x.val.2) ∈ c := fun x => hmem' x
  have hnot : ∀ p : ℕ × ℕ, p ∉ (⊥ : YoungDiagram).cells := by
    intro p
    rw [YoungDiagram.cells_bot]
    simp
  have hcard : (⊥ : YoungDiagram).card + c.card = c.card := by
    show (⊥ : YoungDiagram).cells.card + c.cells.card = c.cells.card
    rw [YoungDiagram.cells_bot, Finset.card_empty, Nat.zero_add]
  unfold lr
  rw [if_pos ⟨bot_le, hcard⟩]
  refine Finset.card_ne_zero.mpr ⟨fun x => ⟨x.val.1, row_lt_card (hmem x)⟩, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · intro x y h _
    exact Fin.le_def.mpr (le_of_eq h)
  · intro x y _ h
    exact Fin.lt_def.mpr h
  · intro i
    rw [YoungDiagram.rowLen_eq_card]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact YoungDiagram.mem_row_iff.mpr
        ⟨hmem' x, congrArg Fin.val (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro cell hcell
      obtain ⟨hc1, hc2⟩ := YoungDiagram.mem_row_iff.mp hcell
      exact ⟨⟨cell, Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hc1, hnot cell⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hc2⟩, rfl⟩
  · intro last i _
    unfold prefixCount
    refine card_le_of_cell_map _ _ (fun p => (p.1 - 1, p.2)) ?_ ?_
    · intro x hx
      obtain ⟨-, hpre, hv⟩ := Finset.mem_filter.mp hx
      have hv' : x.val.1 = i + 1 := hv
      have hy : (x.val.1 - 1, x.val.2) ∈ c := c.up_left_mem (Nat.sub_le _ _) le_rfl (hmem x)
      refine ⟨⟨(x.val.1 - 1, x.val.2),
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hy, hnot _⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_, ?_⟩, rfl⟩
      · show x.val.1 - 1 < last.val.1
        rcases hpre with h | ⟨h, -⟩ <;> omega
      · show x.val.1 - 1 = i
        omega
    · intro x hx x' hx' h
      have hv : x.val.1 = i + 1 := (Finset.mem_filter.mp hx).2.2
      have hv' : x'.val.1 = i + 1 := (Finset.mem_filter.mp hx').2.2
      exact Subtype.ext (Prod.ext (hv.trans hv'.symm) (Prod.mk.inj h).2)

/-- The maximum is positive, so a maximizer has a nonzero coefficient. -/
theorem lr_ne_zero_of_isMaximizer {n : ℕ} {a b c : YoungDiagram} (h : IsMaximizer n a b c) :
    lr a b c ≠ 0 := by
  obtain ⟨⟨-, -, hc⟩, hmax⟩ := h
  have hb0 : (⊥ : YoungDiagram).card = 0 := by
    show (⊥ : YoungDiagram).cells.card = 0
    rw [YoungDiagram.cells_bot, Finset.card_empty]
  have h1 := hmax ⊥ c c ⟨by omega, by omega, hc⟩
  have h2 := lr_bot_self_ne_zero c
  omega

/-- In a tableau of straight shape the label of a box is at least its row index. -/
theorem row_le_label_of_straight {b c : YoungDiagram} {T : Filling c ⊥}
    (hT : IsLittlewoodRichardsonTableau b T) (r : ℕ) :
    ∀ x : SkewBox c ⊥, x.val.1 = r → r ≤ (T x).val := by
  obtain ⟨-, hcol, -, -⟩ := hT
  induction r with
  | zero => exact fun x _ => Nat.zero_le _
  | succ r ih =>
    intro x hx
    have hxc : (x.val.1, x.val.2) ∈ c :=
      (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
    have hyc : (r, x.val.2) ∈ c := c.up_left_mem (by omega) le_rfl hxc
    have hy : (r, x.val.2) ∈ c.cells \ (⊥ : YoungDiagram).cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hyc, YoungDiagram.notMem_bot _⟩
    have h1 := ih ⟨(r, x.val.2), hy⟩ rfl
    have h2 : (T ⟨(r, x.val.2), hy⟩).val < (T x).val :=
      Fin.lt_def.mp (hcol ⟨(r, x.val.2), hy⟩ x rfl (by show r < x.val.1; omega))
    omega

/-- A straight shape has at most one Littlewood-Richardson tableau: `lr ⊥ b c ≤ 1`. -/
theorem lr_bot_le_one (b c : YoungDiagram) : lr ⊥ b c ≤ 1 := by
  classical
  unfold lr
  split_ifs with h
  · refine Finset.card_le_one.mpr ?_
    intro T hT T' hT'
    have h1 := (Finset.mem_filter.mp hT).2
    have h2 := (Finset.mem_filter.mp hT').2
    funext x
    apply Fin.ext
    have e1 : (T x).val = x.val.1 :=
      le_antisymm (label_le_row h1 _ x rfl) (row_le_label_of_straight h1 _ x rfl)
    have e2 : (T' x).val = x.val.1 :=
      le_antisymm (label_le_row h2 _ x rfl) (row_le_label_of_straight h2 _ x rfl)
    omega
  · exact Nat.zero_le _

/-- Two different Littlewood-Richardson tableaux of shape `(m+1, 2, 1) / (2, 1)` and content
`(m, 1)`, for `2 ≤ m`: the label `1` sits in row `1` or in row `2`. -/
theorem two_le_lr_of_cells {m : ℕ} (hm : 2 ≤ m) {a b c : YoungDiagram}
    (ha : ∀ i j : ℕ, (i, j) ∈ a ↔ (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j = 0))
    (hb : ∀ i j : ℕ, (i, j) ∈ b ↔ (i = 0 ∧ j < m) ∨ (i = 1 ∧ j = 0))
    (hc : ∀ i j : ℕ, (i, j) ∈ c ↔ (i = 0 ∧ j < m + 1) ∨ (i = 1 ∧ j < 2) ∨ (i = 2 ∧ j = 0))
    (hac : a.cells.card = 3) (hbc : b.cells.card = m + 1) (hcc : c.cells.card = m + 4) :
    2 ≤ lr a b c := by
  classical
  have hle : a ≤ c := by
    refine SetLike.le_def.mpr ?_
    rintro ⟨i, j⟩ h
    have h1 := (ha i j).mp h
    exact (hc i j).mpr (by omega)
  have hskew : ∀ x : SkewBox c a,
      (x.val.1 = 0 ∧ 2 ≤ x.val.2 ∧ x.val.2 ≤ m) ∨ (x.val.1 = 1 ∧ x.val.2 = 1) ∨
        (x.val.1 = 2 ∧ x.val.2 = 0) := by
    intro x
    have h1 : (x.val.1, x.val.2) ∈ c :=
      (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
    have h3 := (hc _ _).mp h1
    have h4 : ¬ ((x.val.1 = 0 ∧ x.val.2 < 2) ∨ (x.val.1 = 1 ∧ x.val.2 = 0)) := fun h =>
      (Finset.mem_sdiff.mp x.property).2 ((YoungDiagram.mem_cells _).mpr ((ha _ _).mpr h))
    omega
  have hmk : ∀ i j : ℕ, ((i = 0 ∧ 2 ≤ j ∧ j ≤ m) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0)) →
      (i, j) ∈ c.cells \ a.cells := by
    intro i j h
    refine Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr ((hc i j).mpr (by omega)), ?_⟩
    intro h'
    have h2 := (ha i j).mp ((YoungDiagram.mem_cells _).mp h')
    omega
  have hcard0 : 0 < c.card := by
    show 0 < c.cells.card
    omega
  have hcard1 : 1 < c.card := by
    show 1 < c.cells.card
    omega
  have hb0 : b.rowLen 0 = m :=
    eq_of_forall_lt_iff (fun j => by rw [← YoungDiagram.mem_iff_lt_rowLen, hb]; omega)
  have hb1 : b.rowLen 1 = 1 :=
    eq_of_forall_lt_iff (fun j => by rw [← YoungDiagram.mem_iff_lt_rowLen, hb]; omega)
  have hb2 : ∀ k : ℕ, 2 ≤ k → b.rowLen k = 0 := fun k hk =>
    eq_of_forall_lt_iff (fun j => by rw [← YoungDiagram.mem_iff_lt_rowLen, hb]; omega)
  have htot : (Finset.univ : Finset (SkewBox c a)).card = m + 1 := by
    rw [Finset.card_univ, Fintype.card_coe,
      Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]
    omega
  have htab : ∀ r : ℕ, (r = 1 ∨ r = 2) → ∀ T : Filling c a,
      (∀ x, (T x).val = if x.val.1 = r then 1 else 0) → IsLittlewoodRichardsonTableau b T := by
    intro r hr T hTv
    have hrow : ∀ x : SkewBox c a, x.val.1 = r → x.val.2 = 2 - r := by
      intro x hx
      have h := hskew x
      omega
    have hP : (Finset.univ.filter fun x : SkewBox c a => x.val.1 = r).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨⟨(r, 2 - r), hmk r (2 - r) (by omega)⟩, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        exact Subtype.ext (Prod.ext hx (hrow x hx))
      · intro hx
        rw [hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y h _
      exact Fin.le_def.mpr (le_of_eq (by rw [hTv, hTv, h]))
    · intro x y h h'
      exfalso
      have hx := hskew x
      have hy := hskew y
      omega
    · intro i
      have hcases : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val := by omega
      rcases hcases with hi | hi | hi
      · have hiff : ∀ x : SkewBox c a, T x = i ↔ ¬ x.val.1 = r := by
          intro x
          rw [Fin.ext_iff, hTv, hi]
          split_ifs with h <;> simp [h]
        have e : (Finset.univ.filter fun x : SkewBox c a => T x = i) =
            Finset.univ.filter fun x : SkewBox c a => ¬ x.val.1 = r :=
          Finset.filter_congr (fun x _ => hiff x)
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (SkewBox c a)))
          (fun x : SkewBox c a => x.val.1 = r)
        rw [e, hi, hb0]
        omega
      · have hiff : ∀ x : SkewBox c a, T x = i ↔ x.val.1 = r := by
          intro x
          rw [Fin.ext_iff, hTv, hi]
          split_ifs with h <;> simp [h]
        have e : (Finset.univ.filter fun x : SkewBox c a => T x = i) =
            Finset.univ.filter fun x : SkewBox c a => x.val.1 = r :=
          Finset.filter_congr (fun x _ => hiff x)
        rw [e, hi, hb1, hP]
      · rw [hb2 _ hi]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
        intro x _ hx
        have h := hTv x
        rw [hx] at h
        split_ifs at h <;> omega
    · intro last i _
      unfold prefixCount
      refine card_le_of_cell_map _ _ (fun _ => (0, 2)) ?_ ?_
      · intro x hx
        obtain ⟨-, hpre, hv⟩ := Finset.mem_filter.mp hx
        rw [hTv] at hv
        have hxr : x.val.1 = r ∧ i = 0 := by
          split_ifs at hv with h
          exact ⟨h, by omega⟩
        obtain ⟨hxr, hi0⟩ := hxr
        refine ⟨⟨(0, 2), hmk 0 2 (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_, ?_⟩, rfl⟩
        · show 0 < last.val.1
          rcases hpre with h | ⟨h, -⟩ <;> omega
        · rw [hTv]
          show (if (0 : ℕ) = r then 1 else 0) = i
          rw [if_neg (by omega)]
          omega
      · intro x hx x' hx' _
        have hv := (Finset.mem_filter.mp hx).2.2
        have hv' := (Finset.mem_filter.mp hx').2.2
        rw [hTv] at hv hv'
        have e1 : x.val.1 = r := by
          by_contra h
          rw [if_neg h] at hv
          omega
        have e2 : x'.val.1 = r := by
          by_contra h
          rw [if_neg h] at hv'
          omega
        exact Subtype.ext (Prod.ext (e1.trans e2.symm) ((hrow x e1).trans (hrow x' e2).symm))
  have hite : ∀ (p : Prop) [Decidable p],
      ((if p then (⟨1, hcard1⟩ : Fin c.card) else ⟨0, hcard0⟩) : Fin c.card).val =
        if p then 1 else 0 := by
    intro p _
    split_ifs <;> rfl
  have hsum : a.card + b.card = c.card := by
    show a.cells.card + b.cells.card = c.cells.card
    omega
  unfold lr
  rw [if_pos ⟨hle, hsum⟩]
  refine Finset.one_lt_card.mpr
    ⟨fun x => if x.val.1 = 1 then ⟨1, hcard1⟩ else ⟨0, hcard0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htab 1 (Or.inl rfl) _ (fun x => hite _)⟩,
      fun x => if x.val.1 = 2 then ⟨1, hcard1⟩ else ⟨0, hcard0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htab 2 (Or.inr rfl) _ (fun x => hite _)⟩, ?_⟩
  intro heq
  have h3 := congrArg Fin.val (congrFun heq ⟨(2, 0), hmk 2 0 (by omega)⟩)
  simp at h3

/-- A Young diagram with a prescribed finite lower set of cells. -/
theorem exists_diagram (S : Finset (ℕ × ℕ))
    (h : ∀ i j i' j' : ℕ, i' ≤ i → j' ≤ j → (i, j) ∈ S → (i', j') ∈ S) :
    ∃ μ : YoungDiagram, μ.cells = S :=
  ⟨⟨S, fun x y hyx hx => h x.1 x.2 y.1 y.2 hyx.1 hyx.2 hx⟩, rfl⟩

/-- For `6 ≤ n` some eligible triple has coefficient at least `2`. -/
theorem exists_two_le_lr (n : ℕ) (hn : 6 ≤ n) :
    ∃ a b c : YoungDiagram, Eligible n a b c ∧ 2 ≤ lr a b c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  obtain ⟨a, ha⟩ := exists_diagram (insert (1, 0) ({0} ×ˢ Finset.range 2)) (by
    intro i j i' j' hi hj h
    simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Prod.mk.injEq] at h ⊢
    omega)
  obtain ⟨b, hb⟩ := exists_diagram (insert (1, 0) ({0} ×ˢ Finset.range m)) (by
    intro i j i' j' hi hj h
    simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Prod.mk.injEq] at h ⊢
    omega)
  obtain ⟨c, hc⟩ := exists_diagram
    (insert (2, 0) (insert (1, 1) (insert (1, 0) ({0} ×ˢ Finset.range (m + 1))))) (by
    intro i j i' j' hi hj h
    simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Prod.mk.injEq] at h ⊢
    omega)
  have hac : a.cells.card = 3 := by
    rw [ha, Finset.card_insert_of_notMem (by simp), Finset.card_product]
    simp
  have hbc : b.cells.card = m + 1 := by
    rw [hb, Finset.card_insert_of_notMem (by simp), Finset.card_product]
    simp
  have hcc : c.cells.card = m + 4 := by
    rw [hc, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_product]
    simp
  have hac' : a.card = 3 := hac
  have hbc' : b.card = m + 1 := hbc
  have hcc' : c.card = m + 4 := hcc
  refine ⟨a, b, c, ⟨by omega, by omega, by omega⟩,
    two_le_lr_of_cells (m := m) (by omega) ?_ ?_ ?_ hac hbc hcc⟩
  · intro i j
    rw [← YoungDiagram.mem_cells, ha]
    simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Prod.mk.injEq]
    omega
  · intro i j
    rw [← YoungDiagram.mem_cells, hb]
    simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Prod.mk.injEq]
    omega
  · intro i j
    rw [← YoungDiagram.mem_cells, hc]
    simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Prod.mk.injEq]
    omega

/-- For `6 ≤ n` the maximum is at least `2`, so no maximizer has an empty first diagram. -/
theorem ne_bot_of_isMaximizer {n : ℕ} (hn : 6 ≤ n) {a b c : YoungDiagram}
    (h : IsMaximizer n a b c) : a ≠ ⊥ := by
  rintro rfl
  obtain ⟨a', b', c', he, h2⟩ := exists_two_le_lr n hn
  have h3 := h.2 a' b' c' he
  have h4 := lr_bot_le_one b c
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2608_03281_R1.H1 := by
  intro h1 h2 n a b c hn hmax
  have hab := h1 n a b c hn hmax
  refine ⟨hab, content_le_of_lr_ne_zero (lr_ne_zero_of_isMaximizer hmax), ?_⟩
  by_cases hEq : a = b
  · intro i j h h'
    rw [hEq] at h'
    exact absurd h h'
  · exact h2 n a b c hn hmax (ne_bot_of_isMaximizer (by omega) hmax) (lt_of_le_of_ne hab hEq)

end OMA.R_arxiv_2608_03281_R1_H1_R1
