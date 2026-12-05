import OMAStatements.S_oeis_a126764

/-!
# Area asymptotic for L-convex polyominoes (OEIS A126764)

Credit: @vlad-ds

Two cells of an L-convex polyomino can be joined inside the shape with at
most one turn. The count fixes the bottom and left coordinates and keeps
distinct orientations. We prove the conjecture of Guttmann and Kotešovec.

The geometric proof removes the full block of widest rows. Reinsertion is
determined by the horizontal offset and a split in the next-widest block.
The resulting bijection proves the area recurrence for the upstream count.

A positive product counts partitions with three colors and an optional mark
on each odd part size of at least three. If its coefficients are b(n), the
recurrence gives 0 ≤ b(n) − 2 a(n) ≤ 4 (b(n) − b(n−1)) for every n ≥ 1.

The analytic proof evaluates the product on a circle. The eta transformation
gives a Gaussian limit on the central arc. The other arcs contribute a term
that is exponentially smaller. Fourier coefficient extraction gives b(n)'s
asymptotic. The coefficient bound then gives the constant 13 √2 / 768 for a(n).

The main intermediate results are LConvexWidth.area_count,
LConvexCount.discrepancy, and LConvexSaddleCoefficient.b_model_limit.
The theorem OMA.solution at the end has the exact upstream type.

References:
* Guttmann and Kotešovec, A numerical study of L-convex polyominoes and
  201-avoiding ascent sequences, Séminaire Lotharingien de Combinatoire 87B.
* https://oeis.org/A126764
-/

section

open scoped BigOperators

namespace OMA.S_oeis_a126764

private lemma fst_between {s : Finset (ℤ × ℤ)} (hs : IsLConvex s)
    {p q : ℤ × ℤ} (hp : p ∈ s) (hq : q ∈ s) {x : ℤ}
    (hx : x ∈ Set.uIcc p.1 q.1) : x ∈ s.image Prod.fst := by
  rcases hs p hp q hq with h | h
  · exact Finset.mem_image.mpr ⟨(x, p.2), h.1 x hx, rfl⟩
  · exact Finset.mem_image.mpr ⟨(x, q.2), h.2 x hx, rfl⟩

private lemma snd_between {s : Finset (ℤ × ℤ)} (hs : IsLConvex s)
    {p q : ℤ × ℤ} (hp : p ∈ s) (hq : q ∈ s) {y : ℤ}
    (hy : y ∈ Set.uIcc p.2 q.2) : y ∈ s.image Prod.snd := by
  rcases hs p hp q hq with h | h
  · exact Finset.mem_image.mpr ⟨(q.1, y), h.2 y hy, rfl⟩
  · exact Finset.mem_image.mpr ⟨(p.1, y), h.1 y hy, rfl⟩

/-- Each row of an L-convex shape is an integer interval. -/
theorem row_interval {s : Finset (ℤ × ℤ)} (hs : IsLConvex s)
    {u v y : ℤ} (hu : (u, y) ∈ s) (hv : (v, y) ∈ s) {x : ℤ}
    (hx : x ∈ Set.uIcc u v) : (x, y) ∈ s := by
  rcases hs (u, y) hu (v, y) hv with h | h
  · exact h.1 x hx
  · exact h.2 x hx

/-- Each column of an L-convex shape is an integer interval. -/
theorem col_interval {s : Finset (ℤ × ℤ)} (hs : IsLConvex s)
    {u v x : ℤ} (hu : (x, u) ∈ s) (hv : (x, v) ∈ s) {y : ℤ}
    (hy : y ∈ Set.uIcc u v) : (x, y) ∈ s := by
  rcases hs (x, u) hu (x, v) hv with h | h
  · exact h.2 y hy
  · exact h.1 y hy

/-- The horizontal coordinate sets of any two rows are comparable by inclusion. -/
theorem rows_nested {s : Finset (ℤ × ℤ)} (hs : IsLConvex s) (u v : ℤ) :
    (∀ x, (x, u) ∈ s → (x, v) ∈ s) ∨ (∀ x, (x, v) ∈ s → (x, u) ∈ s) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := h
  rcases hs (x, u) hx (y, v) hy with p | p
  · exact hy' (p.1 y Set.right_mem_uIcc)
  · exact hx' (p.1 v Set.right_mem_uIcc)

/-- Interval rows, interval columns, and nested rows suffice for L-convexity. -/
theorem isLConvex_of_nested_rows {s : Finset (ℤ × ℤ)}
    (hr : ∀ u v y, (u, y) ∈ s → (v, y) ∈ s →
      ∀ x ∈ Set.uIcc u v, (x, y) ∈ s)
    (hc : ∀ u v x, (x, u) ∈ s → (x, v) ∈ s →
      ∀ y ∈ Set.uIcc u v, (x, y) ∈ s)
    (hn : ∀ u v, (∀ x, (x, u) ∈ s → (x, v) ∈ s) ∨
      (∀ x, (x, v) ∈ s → (x, u) ∈ s)) : IsLConvex s := by
  intro p hp q hq
  rcases hn p.2 q.2 with h | h
  · have hcorner := h p.1 hp
    exact Or.inr ⟨hc _ _ _ hp hcorner, hr _ _ _ hcorner hq⟩
  · have hcorner := h q.1 hq
    exact Or.inl ⟨hr _ _ _ hp hcorner, hc _ _ _ hcorner hq⟩

/-- The horizontal support of a row of a shape. -/
def rowSupport (s : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ :=
  (s.filter fun p => p.2 = y).image Prod.fst

@[simp] theorem mem_rowSupport {s : Finset (ℤ × ℤ)} {x y : ℤ} :
    x ∈ rowSupport s y ↔ (x, y) ∈ s := by
  simp only [rowSupport, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hm, hv⟩, hu⟩
    cases hu
    cases hv
    exact hm
  · intro hm
    exact ⟨(x, y), ⟨hm, rfl⟩, rfl⟩

theorem rowSupport_nested {s : Finset (ℤ × ℤ)} (hs : IsLConvex s) (u v : ℤ) :
    rowSupport s u ⊆ rowSupport s v ∨ rowSupport s v ⊆ rowSupport s u := by
  simpa only [Finset.subset_iff, mem_rowSupport] using rows_nested hs u v

/-- A nonempty row is determined by its left endpoint and width. -/
theorem rowSupport_eq_Ico {s : Finset (ℤ × ℤ)} (hs : IsLConvex s)
    {y : ℤ} (hy : (rowSupport s y).Nonempty) :
    rowSupport s y =
      Finset.Ico ((rowSupport s y).min' hy)
        ((rowSupport s y).min' hy + ((rowSupport s y).card : ℤ)) := by
  let row := rowSupport s y
  let lo := row.min' hy
  let hi := row.max' hy
  have hlo : lo ∈ row := Finset.min'_mem row hy
  have hhi : hi ∈ row := Finset.max'_mem row hy
  have hle : lo ≤ hi := Finset.min'_le row hi hhi
  have heq : row = Finset.Icc lo hi := by
    ext x
    rw [Finset.mem_Icc]
    constructor
    · intro hx
      exact ⟨Finset.min'_le row x hx, Finset.le_max' row x hx⟩
    · intro hx
      exact mem_rowSupport.mpr
        (row_interval hs (mem_rowSupport.mp hlo) (mem_rowSupport.mp hhi)
          (by rw [Set.uIcc_of_le hle]; exact hx))
  have hcard : (row.card : ℤ) = hi + 1 - lo := by
    have h := congrArg Finset.card heq
    rw [Int.card_Icc] at h
    omega
  change row = Finset.Ico lo (lo + (row.card : ℤ))
  rw [hcard]
  ext x
  rw [heq, Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- A shape is determined by the horizontal support of all its rows. -/
theorem eq_of_rowSupport_eq {s t : Finset (ℤ × ℤ)}
    (h : ∀ y, rowSupport s y = rowSupport t y) : s = t := by
  ext ⟨x, y⟩
  rw [← mem_rowSupport, ← mem_rowSupport, h y]

/-- Realize a finite row profile as a set of integer cells. -/
def shapeOfRows (ys : Finset ℤ) (support : ℤ → Finset ℤ) : Finset (ℤ × ℤ) :=
  ys.biUnion fun y => support y ×ˢ {y}

@[simp] theorem mem_shapeOfRows {ys : Finset ℤ} {support : ℤ → Finset ℤ} {x y : ℤ} :
    (x, y) ∈ shapeOfRows ys support ↔ y ∈ ys ∧ x ∈ support y := by
  simp [shapeOfRows, and_assoc, and_comm, and_left_comm, eq_comm]

theorem rowSupport_shapeOfRows (ys : Finset ℤ) (support : ℤ → Finset ℤ) (y : ℤ) :
    rowSupport (shapeOfRows ys support) y = if y ∈ ys then support y else ∅ := by
  ext x
  by_cases hy : y ∈ ys <;> simp [hy]

/-- A maximal-width row contains every horizontal coordinate in the shape. -/
theorem widest_rowSupport_eq_image {s : Finset (ℤ × ℤ)} (hs : IsLConvex s)
    {y : ℤ} (hmax : ∀ z, (rowSupport s z).card ≤ (rowSupport s y).card) :
    rowSupport s y = s.image Prod.fst := by
  ext x
  constructor
  · exact fun hx => Finset.mem_image.mpr ⟨(x, y), mem_rowSupport.mp hx, rfl⟩
  · rintro hx
    obtain ⟨⟨u, z⟩, hm, rfl⟩ := Finset.mem_image.mp hx
    have hz : u ∈ rowSupport s z := mem_rowSupport.mpr hm
    rcases rowSupport_nested hs z y with ht | ht
    · exact ht hz
    · exact (Finset.eq_of_subset_of_card_le ht (hmax z)).symm ▸ hz

theorem widest_rowSupport_min_eq_zero {s : Finset (ℤ × ℤ)} (hn : IsNormalized s)
    (hs : IsLConvex s) {y : ℤ} (hy : (rowSupport s y).Nonempty)
    (hmax : ∀ z, (rowSupport s z).card ≤ (rowSupport s y).card) :
    (rowSupport s y).min' hy = 0 := by
  have hcopy := hy
  obtain ⟨x, hx⟩ := hcopy
  obtain ⟨⟨p, hp, hpx⟩, _⟩ := hn.2 ⟨(x, y), mem_rowSupport.mp hx⟩
  have hz : 0 ∈ rowSupport s y := by
    rw [widest_rowSupport_eq_image hs hmax]
    exact Finset.mem_image.mpr ⟨p, hp, hpx⟩
  apply le_antisymm (Finset.min'_le _ _ hz)
  exact (hn.1 _ (mem_rowSupport.mp (Finset.min'_mem _ hy))).1

/-- There are no missing row indices in a normalized nonempty shape. -/
theorem normalized_row_indices {s : Finset (ℤ × ℤ)}
    (hn : IsNormalized s) (hs : IsLConvex s) (hne : s.Nonempty) :
    s.image Prod.snd = Finset.Ico 0 ((s.image Prod.snd).card : ℤ) := by
  let rows := s.image Prod.snd
  have hr : rows.Nonempty := Finset.Nonempty.image hne _
  let hi := rows.max' hr
  have hm : hi ∈ rows := Finset.max'_mem rows hr
  obtain ⟨_, ⟨p, hp, hp0⟩⟩ := hn.2 hne
  obtain ⟨q, hq, hqhi⟩ := Finset.mem_image.mp hm
  have hhi : 0 ≤ hi := hqhi ▸ (hn.1 q hq).2
  have heq : rows = Finset.Icc 0 hi := by
    ext y
    rw [Finset.mem_Icc]
    constructor
    · intro hy
      obtain ⟨r, hmem, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hn.1 r hmem).2, Finset.le_max' rows _ hy⟩
    · intro hy
      apply snd_between hs hp hq
      simpa only [hp0, hqhi, Set.uIcc_of_le hhi, Set.mem_Icc] using hy
  have hcard : (rows.card : ℤ) = hi + 1 := by
    have he := congrArg Finset.card heq
    rw [Int.card_Icc] at he
    omega
  change rows = Finset.Ico 0 (rows.card : ℤ)
  rw [hcard]
  ext y
  rw [heq, Finset.mem_Icc, Finset.mem_Ico]
  omega

theorem card_eq_sum_rowWidth (s : Finset (ℤ × ℤ)) :
    s.card = ∑ y ∈ s.image Prod.snd, (rowSupport s y).card := by
  rw [Finset.card_eq_sum_card_image (f := Prod.snd) s]
  apply Finset.sum_congr rfl
  intro y _
  unfold rowSupport
  symm
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  exact Prod.ext heq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

/-- The row indices at least as wide as a given threshold form an interval. -/
theorem rowWidth_superlevel_interval {s : Finset (ℤ × ℤ)} (hs : IsLConvex s)
    {k : ℕ} {u v y : ℤ} (hu : k ≤ (rowSupport s u).card)
    (hv : k ≤ (rowSupport s v).card) (hy : y ∈ Set.uIcc u v) :
    k ≤ (rowSupport s y).card := by
  rcases rowSupport_nested hs u v with h | h
  · apply hu.trans (Finset.card_le_card ?_)
    intro x hx
    exact mem_rowSupport.mpr
      (col_interval hs (mem_rowSupport.mp hx) (mem_rowSupport.mp (h hx)) hy)
  · apply hv.trans (Finset.card_le_card ?_)
    intro x hx
    exact mem_rowSupport.mpr
      (col_interval hs (mem_rowSupport.mp (h hx)) (mem_rowSupport.mp hx) hy)

theorem rowSupport_subset_of_card_le {s : Finset (ℤ × ℤ)} {u v : ℤ}
    (hn : rowSupport s u ⊆ rowSupport s v ∨ rowSupport s v ⊆ rowSupport s u)
    (h : (rowSupport s u).card ≤ (rowSupport s v).card) :
    rowSupport s u ⊆ rowSupport s v := by
  rcases hn with hsub | hsub
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsub h).symm.subset

/-- An equivalent geometry in terms of row intervals, nested row supports, and contiguous
superlevel sets of row widths. -/
theorem isLConvex_iff_rowModel (s : Finset (ℤ × ℤ)) :
    IsLConvex s ↔
      (∀ u v y, (u, y) ∈ s → (v, y) ∈ s → ∀ x ∈ Set.uIcc u v, (x, y) ∈ s) ∧
      (∀ u v, rowSupport s u ⊆ rowSupport s v ∨ rowSupport s v ⊆ rowSupport s u) ∧
      (∀ (k : ℕ) (u v y : ℤ), k ≤ (rowSupport s u).card → k ≤ (rowSupport s v).card →
        y ∈ Set.uIcc u v → k ≤ (rowSupport s y).card) := by
  constructor
  · intro h
    exact ⟨fun _ _ _ p q _ hx => row_interval h p q hx, rowSupport_nested h,
      fun _ _ _ _ hu hv hy => rowWidth_superlevel_interval h hu hv hy⟩
  · rintro ⟨hr, hn, hw⟩
    apply isLConvex_of_nested_rows hr
    · intro u v x hu hv y hy
      rcases le_total (rowSupport s u).card (rowSupport s v).card with h | h
      · exact mem_rowSupport.mp
          (rowSupport_subset_of_card_le (hn u y) (hw _ _ _ _ le_rfl h hy)
            (mem_rowSupport.mpr hu))
      · exact mem_rowSupport.mp
          (rowSupport_subset_of_card_le (hn v y) (hw _ _ _ _ h le_rfl hy)
            (mem_rowSupport.mpr hv))
    · simpa only [Finset.subset_iff, mem_rowSupport] using hn

/-- Exact row data for a normalized L-convex shape. -/
structure AreaRowData where
  height : ℕ
  rows : ℤ → Finset ℤ
  nonempty_iff : ∀ y, (rows y).Nonempty ↔ y ∈ Finset.Ico 0 (height : ℤ)
  intervals : ∀ u v y, u ∈ rows y → v ∈ rows y → ∀ x ∈ Set.uIcc u v, x ∈ rows y
  nested : ∀ u v, rows u ⊆ rows v ∨ rows v ⊆ rows u
  superlevels : ∀ (k : ℕ) (u v y : ℤ), k ≤ (rows u).card → k ≤ (rows v).card →
    y ∈ Set.uIcc u v → k ≤ (rows y).card
  nonnegative : ∀ y x, x ∈ rows y → 0 ≤ x
  touches_zero : 0 < height → ∃ y, 0 ∈ rows y

theorem AreaRowData.ext {a b : AreaRowData} (hh : a.height=b.height)
    (hr : a.rows=b.rows) : a=b := by
  cases a; cases b; congr

noncomputable def areaRowDataShape (d : AreaRowData) : Finset (ℤ × ℤ) :=
  shapeOfRows (Finset.Ico 0 (d.height : ℤ)) d.rows

theorem rowSupport_areaRowDataShape (d : AreaRowData) (y : ℤ) :
    rowSupport (areaRowDataShape d) y = d.rows y := by
  rw [areaRowDataShape, rowSupport_shapeOfRows]
  split_ifs with hy
  · rfl
  · exact (Finset.not_nonempty_iff_eq_empty.mp (fun h => hy ((d.nonempty_iff y).mp h))).symm

theorem areaRowDataShape_isLConvex (d : AreaRowData) : IsLConvex (areaRowDataShape d) := by
  apply (isLConvex_iff_rowModel _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro u v y hu hv x hx
    rw [← mem_rowSupport, rowSupport_areaRowDataShape] at hu hv ⊢
    exact d.intervals u v y hu hv x hx
  · simpa only [rowSupport_areaRowDataShape] using d.nested
  · simpa only [rowSupport_areaRowDataShape] using d.superlevels

theorem areaRowDataShape_isNormalized (d : AreaRowData) :
    IsNormalized (areaRowDataShape d) := by
  constructor
  · rintro ⟨x, y⟩ h
    obtain ⟨hy, hx⟩ := mem_shapeOfRows.mp h
    exact ⟨d.nonnegative y x hx, (Finset.mem_Ico.mp hy).1⟩
  · rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨hy, _⟩ := mem_shapeOfRows.mp h
    have hpos : 0 < d.height := by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hy
      omega
    obtain ⟨u, hu⟩ := d.touches_zero hpos
    obtain ⟨v, hv⟩ := (d.nonempty_iff 0).mpr
      (Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hpos⟩)
    exact ⟨⟨(0, u), mem_rowSupport.mp ((rowSupport_areaRowDataShape d u).symm ▸ hu), rfl⟩,
      ⟨(v, 0), mem_rowSupport.mp ((rowSupport_areaRowDataShape d 0).symm ▸ hv), rfl⟩⟩

theorem image_snd_areaRowDataShape (d : AreaRowData) :
    (areaRowDataShape d).image Prod.snd = Finset.Ico 0 (d.height : ℤ) := by
  ext y
  constructor
  · rintro hy
    obtain ⟨⟨x, t⟩, hm, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_shapeOfRows.mp hm).1
  · intro hy
    obtain ⟨x, hx⟩ := (d.nonempty_iff y).mpr hy
    exact Finset.mem_image.mpr ⟨(x, y), mem_shapeOfRows.mpr ⟨hy, hx⟩, rfl⟩

noncomputable def areaRowDataOfShape (s : Finset (ℤ × ℤ))
    (hn : IsNormalized s) (hs : IsLConvex s) : AreaRowData where
  height := (s.image Prod.snd).card
  rows := rowSupport s
  nonempty_iff := by
    intro y
    have he : s.image Prod.snd = Finset.Ico 0 ((s.image Prod.snd).card : ℤ) := by
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h]
      · exact normalized_row_indices hn hs h
    rw [← he]
    constructor
    · rintro ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨(x, y), mem_rowSupport.mp hx, rfl⟩
    · rintro hy
      obtain ⟨⟨x, z⟩, h, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, mem_rowSupport.mpr h⟩
  intervals := fun u v y hu hv x hx =>
    mem_rowSupport.mpr (row_interval hs (mem_rowSupport.mp hu) (mem_rowSupport.mp hv) hx)
  nested := rowSupport_nested hs
  superlevels := fun _ _ _ _ hu hv hy => rowWidth_superlevel_interval hs hu hv hy
  nonnegative := fun y x h => (hn.1 (x, y) (mem_rowSupport.mp h)).1
  touches_zero := by
    intro h
    obtain ⟨y, hy⟩ := Finset.card_pos.mp h
    obtain ⟨p, hp, _⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨q, hq, hq0⟩, _⟩ := hn.2 ⟨p, hp⟩
    refine ⟨q.2, mem_rowSupport.mpr ?_⟩
    simpa [← hq0] using hq

/-- The row-profile construction is a bijection on normalized L-convex cell sets. -/
noncomputable def areaRowDataEquiv :
    {s : Finset (ℤ × ℤ) // IsNormalized s ∧ IsLConvex s} ≃ AreaRowData where
  toFun s := areaRowDataOfShape s.1 s.2.1 s.2.2
  invFun d := ⟨areaRowDataShape d, areaRowDataShape_isNormalized d, areaRowDataShape_isLConvex d⟩
  left_inv s := by
    apply Subtype.ext
    apply eq_of_rowSupport_eq
    intro y
    exact rowSupport_areaRowDataShape _ _
  right_inv d := by
    apply AreaRowData.ext
    · change ((areaRowDataShape d).image Prod.snd).card = d.height
      rw [image_snd_areaRowDataShape, Int.card_Ico]
      omega
    · funext y
      exact rowSupport_areaRowDataShape _ _

noncomputable def areaRowDataArea (d : AreaRowData) : ℕ :=
  ∑ y ∈ Finset.Ico 0 (d.height : ℤ), (d.rows y).card

theorem areaRowDataShape_card (d : AreaRowData) :
    (areaRowDataShape d).card = areaRowDataArea d := by
  rw [card_eq_sum_rowWidth, image_snd_areaRowDataShape, areaRowDataArea]
  simp only [rowSupport_areaRowDataShape]

theorem areaRowDataOfShape_area (s : Finset (ℤ × ℤ)) (hn : IsNormalized s)
    (hl : IsLConvex s) : areaRowDataArea (areaRowDataOfShape s hn hl) = s.card := by
  rw [← areaRowDataShape_card]
  have h := congrArg Subtype.val (areaRowDataEquiv.left_inv ⟨s, hn, hl⟩)
  exact congrArg Finset.card h

/-- The upstream sequence equals the count of row profiles of the specified total width. -/
theorem a_eq_card_rowData (n : ℕ) :
    a n = Nat.card {d : AreaRowData // areaRowDataArea d = n} := by
  rw [a, ← Nat.card_coe_set_eq]
  apply Nat.card_congr
  refine
    { toFun := fun s => ⟨areaRowDataOfShape s.1 s.2.2.1 s.2.2.2,
        (areaRowDataOfShape_area _ _ _).trans s.2.1⟩
      invFun := fun d => ⟨areaRowDataShape d.1, (areaRowDataShape_card _).trans d.2,
        areaRowDataShape_isNormalized d.1, areaRowDataShape_isLConvex d.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro s
    apply Subtype.ext
    exact congrArg (fun t : {u : Finset (ℤ × ℤ) // IsNormalized u ∧ IsLConvex u} => t.1)
      (areaRowDataEquiv.left_inv ⟨s.1, s.2.2⟩)
  · intro d
    apply Subtype.ext
    exact areaRowDataEquiv.right_inv d.1

/-- The consecutive rows whose widths meet a specified threshold. -/
noncomputable def rowWidthCut (d : AreaRowData) (k : ℕ) : Finset ℤ :=
  (Finset.Ico 0 (d.height : ℤ)).filter fun y => k ≤ (d.rows y).card

theorem rowWidthCut_interval (d : AreaRowData) (k : ℕ)
    {u v y : ℤ} (hu : u ∈ rowWidthCut d k) (hv : v ∈ rowWidthCut d k)
    (hy : y ∈ Set.uIcc u v) : y ∈ rowWidthCut d k := by
  obtain ⟨hu, hwu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hwv⟩ := Finset.mem_filter.mp hv
  obtain ⟨hu0, huh⟩ := Finset.mem_Ico.mp hu
  obtain ⟨hv0, hvh⟩ := Finset.mem_Ico.mp hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, d.superlevels k u v y hwu hwv hy⟩
  · exact (le_min hu0 hv0).trans hy.1
  · exact hy.2.trans_lt (max_lt huh hvh)

theorem rowWidthCut_eq_Ico (d : AreaRowData) {k : ℕ}
    (h : (rowWidthCut d k).Nonempty) :
    rowWidthCut d k = Finset.Ico ((rowWidthCut d k).min' h)
      ((rowWidthCut d k).min' h + ((rowWidthCut d k).card : ℤ)) := by
  let r := rowWidthCut d k
  let lo := r.min' h
  let hi := r.max' h
  have hlo : lo ∈ r := Finset.min'_mem r h
  have hhi : hi ∈ r := Finset.max'_mem r h
  have hle : lo ≤ hi := Finset.min'_le r hi hhi
  have heq : r = Finset.Icc lo hi := by
    ext y
    rw [Finset.mem_Icc]
    constructor
    · intro hy
      exact ⟨Finset.min'_le r y hy, Finset.le_max' r y hy⟩
    · intro hy
      apply rowWidthCut_interval d k hlo hhi
      rw [Set.uIcc_of_le hle, Set.mem_Icc]
      exact hy
  have hcard : (r.card : ℤ) = hi + 1 - lo := by
    have he := congrArg Finset.card heq
    rw [Int.card_Icc] at he
    omega
  change r = Finset.Ico lo (lo + (r.card : ℤ))
  rw [hcard]
  ext y
  rw [heq, Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- The set of row widths that occur in the shape. -/
noncomputable def realizedRowWidths (d : AreaRowData) : Finset ℕ :=
  (Finset.Ico 0 (d.height : ℤ)).image fun y => (d.rows y).card

theorem rowWidthCut_greatest_pos_of_realized (d : AreaRowData) {k : ℕ}
    (hk : k ∈ realizedRowWidths d) : (rowWidthCut d k).Nonempty := by
  obtain ⟨y, hy, hw⟩ := Finset.mem_image.mp hk
  exact ⟨y, Finset.mem_filter.mpr ⟨hy, hw.ge⟩⟩

theorem realizedRowWidths_pos (d : AreaRowData) {k : ℕ}
    (hk : k ∈ realizedRowWidths d) : 0 < k := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.card_pos.mpr ((d.nonempty_iff y).mpr hy)

/-- The normalized original shapes of area `n` lie inside this finite box. -/
noncomputable def cellBox (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (n : ℤ)) ×ˢ (Finset.Ico 0 (n : ℤ))

theorem subset_cellBox {s : Finset (ℤ × ℤ)} (hn : IsNormalized s)
    (hs : IsLConvex s) : s ⊆ cellBox s.card := by
  intro q hq
  obtain ⟨⟨p, hp, hpx⟩, ⟨r, hr, hry⟩⟩ := hn.2 ⟨q, hq⟩
  have hq0 := hn.1 q hq
  have hsubx : Finset.Icc 0 q.1 ⊆ s.image Prod.fst := by
    intro x hx
    apply fst_between hs hp hq
    simpa [hpx, Set.uIcc_of_le hq0.1] using (Finset.mem_Icc.mp hx)
  have hsuby : Finset.Icc 0 q.2 ⊆ s.image Prod.snd := by
    intro y hy
    apply snd_between hs hr hq
    simpa [hry, Set.uIcc_of_le hq0.2] using (Finset.mem_Icc.mp hy)
  have hcx := (Finset.card_le_card hsubx).trans Finset.card_image_le
  have hcy := (Finset.card_le_card hsuby).trans Finset.card_image_le
  rw [Int.card_Icc] at hcx hcy
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨hq0.1, by omega⟩, Finset.mem_Ico.mpr ⟨hq0.2, by omega⟩⟩

/-- A finite family with exactly the membership predicate of the canonical shape count. -/
noncomputable def areaShapes (n : ℕ) : Finset (Finset (ℤ × ℤ)) := by
  classical
  exact ((cellBox n).powersetCard n).filter fun s => IsNormalized s ∧ IsLConvex s

theorem mem_areaShapes {n : ℕ} {s : Finset (ℤ × ℤ)} :
    s ∈ areaShapes n ↔ s.card = n ∧ IsNormalized s ∧ IsLConvex s := by
  classical
  simp only [areaShapes, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, h⟩ => ⟨hc, h⟩, fun ⟨hc, hn, hl⟩ =>
    ⟨⟨hc ▸ subset_cellBox hn hl, hc⟩, hn, hl⟩⟩

theorem a_eq_card_areaShapes (n : ℕ) : a n = (areaShapes n).card := by
  unfold a
  have hs : {s : Finset (ℤ × ℤ) | s.card = n ∧ IsNormalized s ∧ IsLConvex s} =
      (areaShapes n : Set (Finset (ℤ × ℤ))) := by
    ext s
    exact mem_areaShapes.symm
  rw [hs, Set.ncard_coe_finset]

@[simp] theorem a_zero : a 0 = 1 := by
  rw [a_eq_card_areaShapes]
  have h : areaShapes 0 = {∅} := by
    ext s
    rw [mem_areaShapes, Finset.mem_singleton]
    constructor
    · exact fun h => Finset.card_eq_zero.mp h.1
    · rintro rfl
      simp [IsNormalized, IsLConvex]
  rw [h, Finset.card_singleton]

@[simp] theorem a_one : a 1 = 1 := by
  rw [a_eq_card_areaShapes]
  have h : areaShapes 1 = {{(0, 0)}} := by
    ext s
    rw [mem_areaShapes, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hn, _⟩
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
      obtain ⟨⟨u, hu, hux⟩, ⟨v, hv, hvy⟩⟩ := hn.2 (Finset.singleton_nonempty p)
      rw [Finset.mem_singleton] at hu hv
      have hx : p.1 = 0 := hu ▸ hux
      have hy : p.2 = 0 := hv ▸ hvy
      have hp : p = (0, 0) := Prod.ext hx hy
      rw [hp]
    · rintro rfl
      simp [IsNormalized, IsLConvex]
  rw [h, Finset.card_singleton]

/-- The geometric series with integral coefficients. -/
def areaGeom (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if j ∣ n then 1 else 0

/-- The product of the first `k` inverse part-size factors. -/
noncomputable def areaDenomInv (k : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range k, areaGeom (j + 1)

/-- The numerator in Castiglione et al.'s area formula. -/
noncomputable def areaNumerator : ℕ → PowerSeries ℤ
  | 0 => 1
  | 1 => 1 + 2 * PowerSeries.X - PowerSeries.X ^ 2
  | k + 2 => 2 * areaNumerator (k + 1) -
      (1 - PowerSeries.X ^ (k + 2)) ^ 2 * areaNumerator k

/-- The coefficient of the published area series, with its constant term equal to one. -/
noncomputable def areaSeriesCoeff (n : ℕ) : ℤ :=
  (if n = 0 then 1 else 0) + ∑ k ∈ Finset.range n,
    PowerSeries.coeff (n - (k + 1))
      (areaNumerator k * areaDenomInv k ^ 2 * areaGeom (k + 1))

theorem one_sub_X_pow_mul_areaGeom {j : ℕ} (hj : 0 < j) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * areaGeom j = 1 := by
  ext n
  rw [sub_mul, map_sub, one_mul, PowerSeries.coeff_X_pow_mul']
  simp only [areaGeom, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : j ≤ n
  · have hd : j ∣ (n - j) ↔ j ∣ n := by
      rw [Nat.dvd_sub_iff_left h (dvd_refl j)]
    simp [h, hd, show n ≠ 0 by omega]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [show ¬ j ≤ 0 by omega]
    · have hd : ¬ j ∣ n := fun hh => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hh)
      simp [h, hd, hn]

theorem areaDenomInv_succ (k : ℕ) :
    areaDenomInv (k + 1) = areaDenomInv k * areaGeom (k + 1) :=
  Finset.prod_range_succ _ _

noncomputable def areaH : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => areaNumerator k * areaDenomInv (k + 1)

theorem areaH_recurrence (k : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 2)) * areaH (k + 2) =
      2 * areaH (k + 1) - (1 - PowerSeries.X ^ (k + 1)) * areaH k := by
  cases k with
  | zero =>
    simp only [areaH, areaNumerator, areaDenomInv_succ, show areaDenomInv 0 = 1 by rfl,
      one_mul, mul_one]
    let X : PowerSeries ℤ := PowerSeries.X
    have h1 := one_sub_X_pow_mul_areaGeom (j := 1) (by omega)
    have h2 := one_sub_X_pow_mul_areaGeom (j := 2) (by omega)
    calc
      (1 - X ^ 2) * ((1 + 2 * X - X ^ 2) * (areaGeom 1 * areaGeom 2)) =
          (1 + 2 * X - X ^ 2) * areaGeom 1 * ((1 - X ^ 2) * areaGeom 2) := by ring
      _ = (1 + 2 * X - X ^ 2) * areaGeom 1 := by rw [h2, mul_one]
      _ = 2 * areaGeom 1 - (1 - X) * ((1 - X ^ 1) * areaGeom 1) := by ring
      _ = 2 * areaGeom 1 - (1 - X ^ 1) := by rw [h1, mul_one, pow_one]
  | succ k =>
    let X : PowerSeries ℤ := PowerSeries.X
    have h1 := one_sub_X_pow_mul_areaGeom (j := k + 2) (by omega)
    have h2 := one_sub_X_pow_mul_areaGeom (j := k + 3) (by omega)
    change (1 - X ^ (k + 3)) * (areaNumerator (k + 2) * areaDenomInv (k + 3)) =
      2 * (areaNumerator (k + 1) * areaDenomInv (k + 2)) -
        (1 - X ^ (k + 2)) * (areaNumerator k * areaDenomInv (k + 1))
    have cancel {j : ℕ} (e : (1 - X ^ (j + 1)) * areaGeom (j + 1) = 1) :
        (1 - X ^ (j + 1)) * areaDenomInv (j + 1) = areaDenomInv j := by
      rw [areaDenomInv_succ, mul_left_comm, e, mul_one]
    calc
      (1 - X ^ (k + 3)) * (areaNumerator (k + 2) * areaDenomInv (k + 3)) =
          areaNumerator (k + 2) * areaDenomInv (k + 2) := by
        rw [mul_left_comm, cancel h2]
      _ = 2 * (areaNumerator (k + 1) * areaDenomInv (k + 2)) -
            ((1 - X ^ (k + 2)) * (areaNumerator k *
              ((1 - X ^ (k + 2)) * areaDenomInv (k + 2)))) := by
        rw [areaNumerator]
        ring
      _ = _ := by rw [cancel h1]

theorem areaSeriesCoeff_via_H (n : ℕ) :
    areaSeriesCoeff n = (if n = 0 then 1 else 0) + ∑ k ∈ Finset.range n,
      PowerSeries.coeff (n - (k + 1)) (areaH (k + 1) * areaDenomInv k) := by
  unfold areaSeriesCoeff
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [areaH, areaDenomInv_succ]
  ring

@[simp] theorem areaSeriesCoeff_zero : areaSeriesCoeff 0 = 1 := by
  simp [areaSeriesCoeff]

@[simp] theorem areaSeriesCoeff_one : areaSeriesCoeff 1 = 1 := by
  simp [areaSeriesCoeff, areaNumerator, areaDenomInv, areaGeom]

/-- The width contribution, prior to multiplying by the positive multiplicity of maximal rows. -/
noncomputable def areaWidthSeries (k : ℕ) : PowerSeries ℤ :=
  areaNumerator k * areaDenomInv k ^ 2

theorem areaWidthSeries_recurrence (k : ℕ) :
    areaWidthSeries (k + 2) =
      2 * areaGeom (k + 2) ^ 2 * areaWidthSeries (k + 1) -
        areaGeom (k + 1) ^ 2 * areaWidthSeries k := by
  let X : PowerSeries ℤ := PowerSeries.X
  have h : (1 - X ^ (k + 2)) ^ 2 * areaGeom (k + 2) ^ 2 = 1 := by
    rw [← mul_pow, one_sub_X_pow_mul_areaGeom (by omega), one_pow]
  unfold areaWidthSeries
  rw [areaNumerator, areaDenomInv_succ (k + 1)]
  calc
    (2 * areaNumerator (k + 1) - (1 - X ^ (k + 2)) ^ 2 * areaNumerator k) *
        (areaDenomInv (k + 1) * areaGeom (k + 2)) ^ 2 =
        2 * areaGeom (k + 2) ^ 2 * (areaNumerator (k + 1) * areaDenomInv (k + 1) ^ 2) -
        ((1 - X ^ (k + 2)) ^ 2 * areaGeom (k + 2) ^ 2) *
          (areaNumerator k * areaDenomInv (k + 1) ^ 2) := by ring
    _ = _ := by
      rw [h, one_mul]
      conv_lhs => rhs; rw [areaDenomInv_succ k]
      ring

/-- Weighted contribution of all smaller positive widths to width `k+1`. -/
noncomputable def widthPrefix (weight : ℕ → PowerSeries ℤ) (k : ℕ) : PowerSeries ℤ :=
  1 + ∑ j ∈ Finset.range k, ((k : PowerSeries ℤ) - j + 1) * weight j

theorem widthPrefix_recurrence (weight : ℕ → PowerSeries ℤ) (k : ℕ) :
    widthPrefix weight (k + 2) = 2 * widthPrefix weight (k + 1) - widthPrefix weight k +
      2 * weight (k + 1) - weight k := by
  have h : (∑ j ∈ Finset.range k, (((k + 2 : ℕ) : PowerSeries ℤ) - j + 1) * weight j) =
      2 * (∑ j ∈ Finset.range k, (((k + 1 : ℕ) : PowerSeries ℤ) - j + 1) * weight j) -
        ∑ j ∈ Finset.range k, ((k : PowerSeries ℤ) - j + 1) * weight j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  unfold widthPrefix
  rw [Finset.sum_range_succ _ (k + 1)]
  simp only [Finset.sum_range_succ _ k]
  rw [h]
  push_cast
  ring

theorem widthLayer_recurrence (series : ℕ → PowerSeries ℤ)
    (h : ∀ k, series k = widthPrefix (fun j => (areaGeom (j + 1) ^ 2 - 1) * series j) k)
    (k : ℕ) :
    series (k + 2) =
      2 * areaGeom (k + 2) ^ 2 * series (k + 1) -
        areaGeom (k + 1) ^ 2 * series k := by
  rw [h (k + 2), widthPrefix_recurrence, ← h (k + 1), ← h k]
  ring

theorem eq_areaWidthSeries_of_widthPrefix (series : ℕ → PowerSeries ℤ)
    (h : ∀ k, series k = widthPrefix (fun j => (areaGeom (j + 1) ^ 2 - 1) * series j) k)
    (k : ℕ) : series k = areaWidthSeries k := by
  have hs0 : series 0 = 1 := by rw [h 0]; simp [widthPrefix]
  induction k using Nat.twoStepInduction with
  | zero => simpa [areaWidthSeries, areaNumerator, areaDenomInv] using hs0
  | one =>
    have hgeom : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ 2 * areaGeom 1 ^ 2 = 1 := by
      rw [← mul_pow]
      rw [← pow_one (PowerSeries.X : PowerSeries ℤ), one_sub_X_pow_mul_areaGeom (by omega)]
      simp
    calc
      series 1 = 1 + 2 * (areaGeom 1 ^ 2 - 1) := by
        rw [h 1]
        simp only [widthPrefix, Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, sub_zero,
          hs0, mul_one, Nat.zero_add]
        norm_num
      _ = (2 - (1 - PowerSeries.X) ^ 2) * areaGeom 1 ^ 2 := by
        rw [sub_mul, hgeom]
        ring
      _ = areaWidthSeries 1 := by
        simp only [areaWidthSeries, areaNumerator, areaDenomInv_succ,
          show areaDenomInv 0 = 1 by rfl, one_mul]
        ring
  | more k ih0 ih1 =>
    rw [widthLayer_recurrence series h, areaWidthSeries_recurrence, ih0, ih1]

end OMA.S_oeis_a126764

end

section

namespace OMA.S_oeis_a126764

/-- Area-constrained profiles with specified maximum width and its multiplicity. -/
abbrev WidthProfile (w r n : ℕ) :=
  {d : AreaRowData // w ∈ realizedRowWidths d ∧
    (∀ k ∈ realizedRowWidths d, k ≤ w) ∧
    (rowWidthCut d w).card = r ∧ areaRowDataArea d = n}

/-- Count at positive maximum width and multiplicity, indexed by excess area. -/
noncomputable def widthCount (k r e : ℕ) : ℤ :=
  (Nat.card (WidthProfile (k + 1) (r + 1) ((k + 1) * (r + 1) + e)) : ℤ)

end OMA.S_oeis_a126764

end

section

namespace OMA.S_oeis_a126764

namespace AreaRowData

open scoped BigOperators

noncomputable def layerInterval (left : ℤ) (width : ℕ) : Finset ℤ :=
  Finset.Ico left (left + (width : ℤ))

theorem layerInterval_card (left : ℤ) (width : ℕ) :
    (layerInterval left width).card = width := by
  rw [layerInterval, Int.card_Ico]
  omega

theorem interval_between {l h x u v : ℤ} (hu : u ∈ Finset.Ico l h)
    (hv : v ∈ Finset.Ico l h) (hx : x ∈ Set.uIcc u v) : x ∈ Finset.Ico l h := by
  obtain ⟨hu0, hu1⟩ := Finset.mem_Ico.mp hu
  obtain ⟨hv0, hv1⟩ := Finset.mem_Ico.mp hv
  exact Finset.mem_Ico.mpr ⟨(le_min hu0 hv0).trans hx.1, hx.2.trans_lt (max_lt hu1 hv1)⟩

theorem shifted_uIcc {u v y : ℤ} (m : ℤ) (hy : y ∈ Set.uIcc u v) :
    y - m ∈ Set.uIcc (u - m) (v - m) := by
  rcases le_total u v with h | h
  · rw [Set.uIcc_of_le h, Set.mem_Icc] at hy
    rw [Set.uIcc_of_le (sub_le_sub_right h m), Set.mem_Icc]
    omega
  · rw [Set.uIcc_of_ge h, Set.mem_Icc] at hy
    rw [Set.uIcc_of_ge (sub_le_sub_right h m), Set.mem_Icc]
    omega

private theorem split_sum_Ico (f : ℤ → ℕ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ y ∈ Finset.Ico a c, f y) =
      (∑ y ∈ Finset.Ico a b, f y) + ∑ y ∈ Finset.Ico b c, f y := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc]
  apply Finset.sum_union
  rw [Finset.disjoint_left]
  intro i hi hj
  exact lt_irrefl _ ((Finset.mem_Ico.mp hi).2.trans_le (Finset.mem_Ico.mp hj).1)

/-- The first original row in the nonempty cut. -/
noncomputable def cutStart (d : AreaRowData) (k : ℕ) (h : (rowWidthCut d k).Nonempty) : ℤ :=
  (rowWidthCut d k).min' h

theorem cutStart_mem (d : AreaRowData) (k : ℕ) (h : (rowWidthCut d k).Nonempty) :
    cutStart d k h ∈ rowWidthCut d k := Finset.min'_mem _ _

theorem cutStart_nonnegative (d : AreaRowData) (k : ℕ)
    (h : (rowWidthCut d k).Nonempty) : 0 ≤ cutStart d k h :=
  (Finset.mem_Ico.mp (Finset.mem_filter.mp (cutStart_mem d k h)).1).1

theorem cut_mem_iff_shift (d : AreaRowData) (k : ℕ)
    (h : (rowWidthCut d k).Nonempty) (y : ℤ) :
    y ∈ rowWidthCut d k ↔ y - cutStart d k h ∈ Finset.Ico 0 ((rowWidthCut d k).card : ℤ) := by
  conv_lhs => rw [rowWidthCut_eq_Ico d h]
  simp only [Finset.mem_Ico]
  change (cutStart d k h ≤ y ∧ y < cutStart d k h + (rowWidthCut d k).card) ↔
    (0 ≤ y - cutStart d k h ∧ y - cutStart d k h < (rowWidthCut d k).card)
  omega

end AreaRowData
end OMA.S_oeis_a126764

namespace OMA.S_oeis_a126764

open scoped BigOperators

namespace AreaRowData

theorem width_le_of_realized_le {d : AreaRowData} {w : ℕ}
    (hw : ∀ k ∈ realizedRowWidths d, k ≤ w) (y : ℤ) : (d.rows y).card ≤ w := by
  by_cases hy : y ∈ Finset.Ico 0 (d.height : ℤ)
  · exact hw _ (Finset.mem_image_of_mem _ hy)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hy ((d.nonempty_iff y).mp h))
    simp [hempty]

theorem row_subset_width {d : AreaRowData} {w : ℕ}
    (hw : w ∈ realizedRowWidths d) (hm : ∀ k ∈ realizedRowWidths d, k ≤ w) (y : ℤ) :
    d.rows y ⊆ layerInterval 0 w := by
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hw
  let s := areaRowDataShape d
  have hs : IsLConvex s := areaRowDataShape_isLConvex d
  have hn : IsNormalized s := areaRowDataShape_isNormalized d
  have hmax (t : ℤ) : (rowSupport s t).card ≤ (rowSupport s z).card := by
    simp only [s, rowSupport_areaRowDataShape, hz]
    exact width_le_of_realized_le hm t
  have hpos := realizedRowWidths_pos d hw
  have hb : (rowSupport s z).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [s, rowSupport_areaRowDataShape, hz] using hpos
  have hrow := rowSupport_eq_Ico hs hb
  rw [widest_rowSupport_min_eq_zero hn hs hb hmax] at hrow
  simp only [s, rowSupport_areaRowDataShape, hz, zero_add] at hrow
  have hsub : rowSupport s y ⊆ rowSupport s z :=
    rowSupport_subset_of_card_le (rowSupport_nested hs y z) (hmax y)
  simpa [s, rowSupport_areaRowDataShape, hrow, layerInterval] using hsub

def WideBand (split : ℤ) (r : ℕ) (y : ℤ) : Prop :=
  split ≤ y ∧ y < split + (r : ℤ)

instance (split : ℤ) (r : ℕ) (y : ℤ) : Decidable (WideBand split r y) :=
  inferInstanceAs (Decidable (_ ∧ _))

def backRow (split : ℤ) (r : ℕ) (anchor y : ℤ) : ℤ :=
  if y < split then y else if y < split + (r : ℤ) then anchor else y - r

theorem backRow_monotone {split anchor : ℤ} {r : ℕ}
    (ha : anchor = split ∨ anchor + 1 = split) :
    Monotone (backRow split r anchor) := by
  intro y z h
  rcases ha with h₁ | h₂ <;> unfold backRow <;> split_ifs <;> omega

theorem backRow_mem_iff {split anchor : ℤ} {r h : ℕ}
    (hs : 0 ≤ split ∧ split ≤ (h : ℤ)) (y : ℤ) (hy : ¬WideBand split r y) :
    backRow split r anchor y ∈ Finset.Ico 0 (h : ℤ) ↔
      y ∈ Finset.Ico 0 ((h + r : ℕ) : ℤ) := by
  unfold WideBand at hy
  simp only [Finset.mem_Ico, Nat.cast_add, backRow]
  split_ifs <;> omega

theorem wideBand_outer {split y : ℤ} {r h : ℕ}
    (hs : 0 ≤ split ∧ split ≤ (h : ℤ)) (hy : WideBand split r y) :
    y ∈ Finset.Ico 0 ((h + r : ℕ) : ℤ) := by
  unfold WideBand at hy
  apply Finset.mem_Ico.mpr
  push_cast
  omega

def moveRow (s : Finset ℤ) (off : ℤ) : Finset ℤ := s.image fun x => x + off

@[simp] theorem mem_moveRow {s : Finset ℤ} {off x : ℤ} :
    x ∈ moveRow s off ↔ x - off ∈ s := by
  unfold moveRow
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - off, h, sub_add_cancel _ _⟩

@[simp] theorem card_moveRow (s : Finset ℤ) (off : ℤ) : (moveRow s off).card = s.card := by
  apply Finset.card_image_of_injective
  intro a b h
  change a + off = b + off at h
  omega

theorem moveRow_subset {s t : Finset ℤ} (h : s ⊆ t) (off : ℤ) : moveRow s off ⊆ moveRow t off := by
  intro x hx
  exact mem_moveRow.mpr (h (mem_moveRow.mp hx))

noncomputable def insertedWideRows (d : AreaRowData) (w r : ℕ) (off split anchor y : ℤ) :
    Finset ℤ :=
  if WideBand split r y then layerInterval 0 w else moveRow (d.rows (backRow split r anchor y)) off

theorem insertedWideRows_card (d : AreaRowData) (w r : ℕ) (off split anchor y : ℤ) :
    (insertedWideRows d w r off split anchor y).card =
      if WideBand split r y then w else (d.rows (backRow split r anchor y)).card := by
  by_cases hy : WideBand split r y <;> simp [insertedWideRows, hy, layerInterval_card]

theorem movedRow_subset_wide {d : AreaRowData} {j w : ℕ}
    (hj : j ∈ realizedRowWidths d) (hm : ∀ k ∈ realizedRowWidths d, k ≤ j)
    {off : ℤ} (ho : 0 ≤ off ∧ off + (j : ℤ) ≤ w) (y : ℤ) :
    moveRow (d.rows y) off ⊆ layerInterval 0 w := by
  intro x hx
  have ht := Finset.mem_Ico.mp (row_subset_width hj hm y (mem_moveRow.mp hx))
  apply Finset.mem_Ico.mpr
  omega

/-- Insert a wider plateau at a cut next to a maximal row of the existing shape. -/
noncomputable def insertWide (d : AreaRowData) (j w r : ℕ) (off split anchor : ℤ)
    (hj : j ∈ realizedRowWidths d) (hm : ∀ k ∈ realizedRowWidths d, k ≤ j)
    (hw : j < w) (hr : 0 < r) (ho : 0 ≤ off ∧ off + (j : ℤ) ≤ w)
    (hs : 0 ≤ split ∧ split ≤ (d.height : ℤ))
    (ha : anchor ∈ rowWidthCut d j) (has : anchor = split ∨ anchor + 1 = split) :
    AreaRowData where
  height := d.height + r
  rows := insertedWideRows d w r off split anchor
  nonempty_iff y := by
    rw [← Finset.card_pos, insertedWideRows_card]
    by_cases hy : WideBand split r y
    · exact iff_of_true (by simp [hy]; omega) (wideBand_outer hs hy)
    · rw [if_neg hy, Finset.card_pos, d.nonempty_iff, backRow_mem_iff hs y hy]
  intervals u v y hu hv x hx := by
    by_cases h : WideBand split r y
    · simp only [insertedWideRows, if_pos h] at hu hv ⊢
      exact interval_between hu hv hx
    · simp only [insertedWideRows, if_neg h, mem_moveRow] at hu hv ⊢
      exact d.intervals _ _ _ hu hv _ (shifted_uIcc off hx)
  nested u v := by
    by_cases hu : WideBand split r u <;> by_cases hv : WideBand split r v
    · simp [insertedWideRows, hu, hv]
    · exact Or.inr (by simpa [insertedWideRows, hu, hv] using
        movedRow_subset_wide hj hm ho (backRow split r anchor v))
    · exact Or.inl (by simpa [insertedWideRows, hu, hv] using
        movedRow_subset_wide hj hm ho (backRow split r anchor u))
    · rcases d.nested (backRow split r anchor u) (backRow split r anchor v) with h | h
      · exact Or.inl (by simpa [insertedWideRows, hu, hv] using moveRow_subset h off)
      · exact Or.inr (by simpa [insertedWideRows, hu, hv] using moveRow_subset h off)
  superlevels k u v y hu hv hy := by
    simp only [insertedWideRows_card] at hu hv ⊢
    by_cases hk : k ≤ j
    · have back (z : ℤ) (hz : k ≤ if WideBand split r z then w else
          (d.rows (backRow split r anchor z)).card) :
          k ≤ (d.rows (backRow split r anchor z)).card := by
        by_cases hb : WideBand split r z
        · have hz' : backRow split r anchor z = anchor := by
            unfold backRow
            unfold WideBand at hb
            rw [if_neg (by omega), if_pos hb.2]
          rw [hz']
          exact hk.trans (Finset.mem_filter.mp ha).2
        · simpa [hb] using hz
      by_cases h : WideBand split r y
      · simpa [h] using hk.trans hw.le
      · rw [if_neg h]
        exact d.superlevels k _ _ _ (back u hu) (back v hv) ((backRow_monotone has).mapsTo_uIcc hy)
    · have onlyBand (z : ℤ) (hz : k ≤ if WideBand split r z then w else
          (d.rows (backRow split r anchor z)).card) : WideBand split r z := by
        by_contra h
        rw [if_neg h] at hz
        exact hk (hz.trans (width_le_of_realized_le hm _))
      have hwide : WideBand split r y := by
        have u' := onlyBand u hu
        have v' := onlyBand v hv
        exact ⟨(le_min u'.1 v'.1).trans hy.1, hy.2.trans_lt (max_lt u'.2 v'.2)⟩
      simpa [hwide, onlyBand u hu] using hu
  nonnegative y x hx := by
    by_cases hb : WideBand split r y
    · exact (Finset.mem_Ico.mp (by simpa [insertedWideRows, hb, layerInterval] using hx)).1
    · exact (Finset.mem_Ico.mp (movedRow_subset_wide hj hm ho _
        (by simpa [insertedWideRows, hb] using hx))).1
  touches_zero _ := by
    refine ⟨split, ?_⟩
    have hb : WideBand split r split := by unfold WideBand; omega
    simp [insertedWideRows, hb, layerInterval]
    omega

end AreaRowData
end OMA.S_oeis_a126764

namespace OMA.S_oeis_a126764.AreaRowData

def frontRow (split : ℤ) (r : ℕ) (y : ℤ) : ℤ :=
  if y < split then y else y + r

theorem frontRow_monotone (split : ℤ) (r : ℕ) : Monotone (frontRow split r) := by
  intro x y h
  unfold frontRow
  split_ifs <;> omega

theorem frontRow_not_wide (split : ℤ) (r : ℕ) (y : ℤ) :
    ¬WideBand split r (frontRow split r y) := by
  unfold WideBand frontRow
  split_ifs <;> omega

theorem back_front (split anchor : ℤ) (r : ℕ) (y : ℤ) :
    backRow split r anchor (frontRow split r y) = y := by
  unfold backRow frontRow
  split_ifs <;> omega

theorem front_back {split anchor y : ℤ} {r : ℕ} (hy : ¬WideBand split r y) :
    frontRow split r (backRow split r anchor y) = y := by
  unfold WideBand at hy
  unfold backRow frontRow
  split_ifs <;> omega

theorem frontRow_mem_iff {split : ℤ} {r h : ℕ}
    (hs : 0 ≤ split ∧ split ≤ (h : ℤ)) (y : ℤ) :
    frontRow split r y ∈ Finset.Ico 0 ((h + r : ℕ) : ℤ) ↔
      y ∈ Finset.Ico 0 (h : ℤ) := by
  simp only [Finset.mem_Ico, Nat.cast_add, frontRow]
  split_ifs <;> omega

theorem moveRow_moveRow (s : Finset ℤ) (off other : ℤ) :
    moveRow (moveRow s off) other = moveRow s (off + other) := by
  ext x
  simp only [mem_moveRow]
  rw [show x - other - off = x - (off + other) by ring]

@[simp] theorem moveRow_zero (s : Finset ℤ) : moveRow s 0 = s := by
  ext x
  simp

theorem moveRow_interval (lo off : ℤ) (w : ℕ) :
    moveRow (layerInterval lo w) off = layerInterval (lo + off) w := by
  ext x
  rw [mem_moveRow]
  simp only [layerInterval, Finset.mem_Ico]
  omega

/-- Remove a widest plateau and shift the remaining rows to their coordinate origin. -/
noncomputable def removeWide (d : AreaRowData) (j r : ℕ) (off split : ℤ)
    (hr : r ≤ d.height)
    (hs : 0 ≤ split ∧ split ≤ ((d.height - r : ℕ) : ℤ))
    (hsub : ∀ y, ¬WideBand split r y → d.rows y ⊆ layerInterval off j)
    (hex : ∃ y, ¬WideBand split r y ∧ d.rows y = layerInterval off j)
    (hj : 0 < j) : AreaRowData where
  height := d.height - r
  rows y := moveRow (d.rows (frontRow split r y)) (-off)
  nonempty_iff y := by
    have hd : d.height - r + r = d.height := Nat.sub_add_cancel hr
    rw [← Finset.card_pos, card_moveRow, Finset.card_pos, d.nonempty_iff]
    have hf := frontRow_mem_iff (r := r) hs y
    rw [hd] at hf
    exact hf
  intervals u v y hu hv x hx := by
    simp only [mem_moveRow] at hu hv ⊢
    exact d.intervals _ _ _ hu hv _ (shifted_uIcc (-off) hx)
  nested u v := by
    rcases d.nested (frontRow split r u) (frontRow split r v) with h | h
    · exact Or.inl (moveRow_subset h _)
    · exact Or.inr (moveRow_subset h _)
  superlevels k u v y hu hv hy := by
    simp only [card_moveRow] at hu hv ⊢
    exact d.superlevels k _ _ _ hu hv ((frontRow_monotone split r).mapsTo_uIcc hy)
  nonnegative y x hx := by
    have h := moveRow_subset (hsub _ (frontRow_not_wide _ _ _)) (-off) hx
    rw [moveRow_interval, add_neg_cancel] at h
    exact (Finset.mem_Ico.mp h).1
  touches_zero _ := by
    obtain ⟨y, hy, he⟩ := hex
    refine ⟨backRow split r 0 y, ?_⟩
    rw [front_back hy, he, moveRow_interval, add_neg_cancel]
    apply Finset.mem_Ico.mpr
    unfold layerInterval at *
    exact ⟨le_rfl, by omega⟩

theorem removeWide_width {d : AreaRowData} {j r : ℕ} {off split : ℤ}
    {hr hs hsub hex hj} :
    j ∈ realizedRowWidths (removeWide d j r off split hr hs hsub hex hj) := by
  have hexCopy := hex
  obtain ⟨y, hy, he⟩ := hexCopy
  let core := removeWide d j r off split hr hs hsub hex hj
  let z := backRow split r 0 y
  have hc : (core.rows z).card = j := by
    change (moveRow (d.rows (frontRow split r (backRow split r 0 y))) (-off)).card = j
    rw [card_moveRow, front_back hy, he, layerInterval_card]
  have hz : z ∈ Finset.Ico 0 (core.height : ℤ) := by
    apply (core.nonempty_iff z).mp
    apply Finset.card_pos.mp
    rwa [hc]
  exact Finset.mem_image.mpr ⟨z, hz, hc⟩

theorem removeWide_max {d : AreaRowData} {j r : ℕ} {off split : ℤ}
    {hr hs hsub hex hj} :
    ∀ k ∈ realizedRowWidths (removeWide d j r off split hr hs hsub hex hj), k ≤ j := by
  intro k hk
  obtain ⟨y, _, h⟩ := Finset.mem_image.mp hk
  change (moveRow (d.rows (frontRow split r y)) (-off)).card = k at h
  rw [card_moveRow] at h
  rw [← h, ← layerInterval_card off j]
  exact Finset.card_le_card (hsub _ (frontRow_not_wide _ _ _))

end OMA.S_oeis_a126764.AreaRowData

namespace OMA.S_oeis_a126764.AreaRowData

open scoped BigOperators

theorem sum_wide_decomposition {h r w : ℕ} {s : ℤ}
    (hs : 0 ≤ s ∧ s ≤ (h : ℤ)) (f g : ℤ → ℕ)
    (hf : ∀ y, f (frontRow s r y) = g y)
    (hw : ∀ y, WideBand s r y → f y = w) :
    (∑ y ∈ Finset.Ico 0 ((h + r : ℕ) : ℤ), f y) =
      (∑ y ∈ Finset.Ico 0 (h : ℤ), g y) + r * w := by
  have hr : s ≤ s + (r : ℤ) := by omega
  have hend : s + (r : ℤ) ≤ ((h + r : ℕ) : ℤ) := by push_cast; omega
  have h₁ : (∑ y ∈ Finset.Ico 0 s, f y) = ∑ y ∈ Finset.Ico 0 s, g y := by
    apply Finset.sum_congr rfl
    intro y hy
    have hy' := (Finset.mem_Ico.mp hy).2
    simpa [frontRow, hy'] using hf y
  have h₂ : (∑ y ∈ Finset.Ico s (s + (r : ℤ)), f y) = r * w := by
    calc
      _ = ∑ _y ∈ Finset.Ico s (s + (r : ℤ)), w := by
        apply Finset.sum_congr rfl
        intro y hy
        exact hw y (Finset.mem_Ico.mp hy)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico]; simp
  have h₃ : (∑ y ∈ Finset.Ico (s + (r : ℤ)) ((h + r : ℕ) : ℤ), f y) =
      ∑ y ∈ Finset.Ico s (h : ℤ), g y := by
    rw [Nat.cast_add, ← Finset.sum_Ico_add']
    apply Finset.sum_congr rfl
    intro y hy
    have hy' : ¬ y < s := not_lt.mpr (Finset.mem_Ico.mp hy).1
    simpa [frontRow, hy'] using hf y
  rw [split_sum_Ico f (hs.1.trans hr) hend, split_sum_Ico f hs.1 hr, h₁, h₂, h₃,
    split_sum_Ico g hs.1 hs.2]
  omega

theorem insertedWideRows_front (d : AreaRowData) (w r : ℕ) (off split anchor y : ℤ) :
    insertedWideRows d w r off split anchor (frontRow split r y) = moveRow (d.rows y) off := by
  rw [insertedWideRows, if_neg (frontRow_not_wide _ _ _), back_front]

theorem insertWide_area {d : AreaRowData} {j w r : ℕ} {off split anchor : ℤ}
    {hj hm hw hr ho hs ha has} :
    areaRowDataArea (insertWide d j w r off split anchor hj hm hw hr ho hs ha has) =
      areaRowDataArea d + r * w := by
  change (∑ y ∈ Finset.Ico 0 ((d.height+r : ℕ) : ℤ),
    (insertedWideRows d w r off split anchor y).card) = _
  apply sum_wide_decomposition hs
  · intro y
    simp [insertedWideRows_front]
  · intro y hy
    simp [insertedWideRows, hy, layerInterval_card]

theorem insertWide_cut {d : AreaRowData} {j w r : ℕ} {off split anchor : ℤ}
    {hj hm hw hr ho hs ha has} :
    rowWidthCut (insertWide d j w r off split anchor hj hm hw hr ho hs ha has) w =
      Finset.Ico split (split + (r : ℤ)) := by
  ext y
  simp only [rowWidthCut, Finset.mem_filter, Finset.mem_Ico]
  change (_ ∧ w ≤ (insertedWideRows d w r off split anchor y).card) ↔ _
  rw [insertedWideRows_card]
  by_cases hy : WideBand split r y
  · have ho' := Finset.mem_Ico.mp (wideBand_outer hs hy)
    rw [if_pos hy]
    exact iff_of_true ⟨ho', le_rfl⟩ hy
  · have hh := width_le_of_realized_le hm (backRow split r anchor y)
    simp only [if_neg hy]
    have hlt := hh.trans_lt hw
    have hn : ¬(split ≤ y ∧ y < split + (r : ℤ)) := hy
    simp [hn, not_le.mpr hlt]

theorem insertWide_max {d : AreaRowData} {j w r : ℕ} {off split anchor : ℤ}
    {hj hm hw hr ho hs ha has} :
    ∀ k ∈ realizedRowWidths (insertWide d j w r off split anchor hj hm hw hr ho hs ha has),
      k ≤ w := by
  intro k hk
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hk
  change (insertedWideRows d w r off split anchor y).card ≤ w
  rw [insertedWideRows_card]
  split_ifs
  · exact le_rfl
  · exact (width_le_of_realized_le hm _).trans hw.le

theorem insertWide_width {d : AreaRowData} {j w r : ℕ} {off split anchor : ℤ}
    {hj hm hw hr ho hs ha has} :
    w ∈ realizedRowWidths (insertWide d j w r off split anchor hj hm hw hr ho hs ha has) := by
  have hb : WideBand split r split := by unfold WideBand; omega
  refine Finset.mem_image.mpr ⟨split, wideBand_outer hs hb, ?_⟩
  change (insertedWideRows d w r off split anchor split).card = w
  rw [insertedWideRows_card, if_pos hb]

theorem insertWide_heightMultiplicity {d : AreaRowData} {j w r : ℕ} {off split anchor : ℤ}
    {hj hm hw hr ho hs ha has} :
    (rowWidthCut (insertWide d j w r off split anchor hj hm hw hr ho hs ha has) w).card = r := by
  rw [insertWide_cut, Int.card_Ico]
  simp

theorem removeWide_area {d : AreaRowData} {j r w : ℕ} {off split : ℤ}
    {hr hs hsub hex hj}
    (hw : ∀ y, WideBand split r y → (d.rows y).card = w) :
    areaRowDataArea d =
      areaRowDataArea (removeWide d j r off split hr hs hsub hex hj) + r * w := by
  have hheight : d.height-r+r=d.height := Nat.sub_add_cancel hr
  unfold areaRowDataArea
  conv_lhs => rw [← hheight]
  exact sum_wide_decomposition hs _ _ (fun y => (card_moveRow _ _).symm) hw

end OMA.S_oeis_a126764.AreaRowData

end

section

/-! Coefficient comparison for the equation
  (1-t)^2 J(t) = (1+q t^2) J(qt) + (1-t)^2 S(t).
An array records the coefficient of t^k q^n, in that order. -/
namespace LConvexCoefficients

abbrev Array2 := ℕ → ℕ → ℤ

/-- The coefficient of q^n after multiplication by q^d. -/
def shift (f : ℕ → ℤ) (d n : ℕ) : ℤ :=
  if d ≤ n then f (n - d) else 0

/-- The coefficient of t^k q^n in (1+q t²)/(1-t)² times J(qt). -/
def step (f : Array2) (k n : ℕ) : ℤ :=
  shift (f k) k n +
    ∑ j ∈ Finset.range k,
      (((k - j + 1 : ℕ) : ℤ) * shift (f j) j n +
      ((k - j - 1 : ℕ) : ℤ) * shift (f j) (j+1) n)

def Solves (f source : Array2) : Prop :=
  ∀ k n, 0 < k → f k n = step f k n + source k n

private theorem shift_mono_at {f g : ℕ → ℤ} {d n : ℕ}
    (h : d ≤ n → f (n-d) ≤ g (n-d)) : shift f d n ≤ shift g d n := by
  unfold shift
  split <;> simp_all

/-- A larger source and initial row produce larger coefficients everywhere. -/
theorem comparison {f g s u : Array2} (hf : Solves f s) (hg : Solves g u)
    (h0 : ∀ n, f 0 n ≤ g 0 n) (hs : ∀ k n, 0 < k → s k n ≤ u k n) :
    ∀ k n, f k n ≤ g k n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro n
    by_cases hk : k = 0
    · simpa [hk] using h0 n
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      rw [hf k n hk', hg k n hk']
      apply add_le_add _ (hs k n hk')
      unfold step
      apply add_le_add
      · exact shift_mono_at (fun h => ihn (n-k) (by omega))
      · apply Finset.sum_le_sum
        intro j hj
        have hlt : j < k := Finset.mem_range.mp hj
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (shift_mono_at (fun _ => ihk j hlt _)) (by positivity)
        · exact mul_le_mul_of_nonneg_left (shift_mono_at (fun _ => ihk j hlt _)) (by positivity)

theorem unique {f g s : Array2} (hf : Solves f s) (hg : Solves g s)
    (h0 : ∀ n, f 0 n = g 0 n) : f = g := by
  funext k n
  exact le_antisymm (comparison hf hg (fun n => (h0 n).le) (by simp) k n)
    (comparison hg hf (fun n => (h0 n).ge) (by simp) k n)

def unitSeries : Array2 := fun k n => if k = 0 ∧ n = 0 then 1 else 0

def atom (value : ℤ) (n : ℕ) : ℤ := if n = 0 then value else 0

/-- Sources after division by (1-t)^2 for P, H and K. -/
def productSource : Array2 := fun _ _ => 0
def areaSource : Array2 := fun k n => -atom (k : ℤ) n
def errorSource : Array2 := fun k n => atom ((k-1 : ℕ) : ℤ) n

private theorem mono_atom {a b : ℤ} (h : a ≤ b) (n : ℕ) : atom a n ≤ atom b n := by
  unfold atom
  split <;> simp_all

theorem area_le_product {H P : Array2} (hh : Solves H areaSource)
    (hp : Solves P productSource) (h0 : ∀ n, H 0 n = P 0 n) :
    ∀ k n, H k n ≤ P k n := by
  apply comparison hh hp (fun n => (h0 n).le)
  intro k n _
  simp [areaSource, productSource, atom]
  split <;> simp_all

theorem zero_le_error {K : Array2} (hK : Solves K errorSource)
    (h0 : ∀ n, K 0 n = 0) : ∀ k n, 0 ≤ K k n := by
  have hz : Solves (fun _ _ => 0) productSource := by simp [Solves, step, shift, productSource]
  apply comparison hz hK (by simp [h0])
  intro k n _
  simp [productSource, errorSource, atom]
  split <;> omega


private theorem shift_add (f g : ℕ → ℤ) (d n : ℕ) :
    shift (fun m => f m + g m) d n = shift f d n + shift g d n := by
  unfold shift
  split <;> simp

private theorem shift_swap (f : ℕ → ℤ) (d e n : ℕ) :
    shift (shift f d) e n = shift (shift f e) d n := by
  unfold shift
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

def plus (f g : Array2) : Array2 := fun k n => f k n + g k n

def shiftRows (f : Array2) (d : ℕ) : Array2 := fun k => shift (f k) d

theorem step_add (f g : Array2) (k n : ℕ) :
    step (plus f g) k n = step f k n + step g k n := by
  have h (j : ℕ) : plus f g j = fun m => f j m + g j m := rfl
  simp only [step, h, shift_add, mul_add, Finset.sum_add_distrib]
  abel

theorem step_shift (f : Array2) (d k n : ℕ) :
    step (shiftRows f d) k n = shift (step f k) d n := by
  simp only [step, shiftRows, shift_swap _ d]
  unfold shift
  split <;> simp_all [step, shift]

theorem solves_add {f g s u : Array2} (hf : Solves f s) (hg : Solves g u) :
    Solves (plus f g) (plus s u) := by
  intro k n hk
  rw [step_add]
  simp only [plus, hf k n hk, hg k n hk]
  abel

theorem solves_shift {f s : Array2} (hf : Solves f s) (d : ℕ) :
    Solves (shiftRows f d) (shiftRows s d) := by
  intro k n hk
  rw [step_shift]
  simp only [shiftRows, shift]
  split
  · apply hf _ _ hk
  · simp

def unitSource : Array2 := fun k n =>
  - (atom ((k + 1 : ℕ) : ℤ) n + shift (atom ((k - 1 : ℕ) : ℤ)) 1 n)

theorem unit_solves : Solves unitSeries unitSource := by
  intro k n hk
  have hk' : k ≠ 0 := by omega
  have hsum : (∑ j ∈ Finset.range k,
      (((k - j + 1 : ℕ) : ℤ) * shift (unitSeries j) j n +
      ((k - j - 1 : ℕ) : ℤ) * shift (unitSeries j) (j+1) n)) =
      ((k+1 : ℕ) : ℤ) * shift (unitSeries 0) 0 n +
      ((k-1 : ℕ) : ℤ) * shift (unitSeries 0) 1 n := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [unitSeries, hj, shift]
    · simp [hk]
  simp only [step, hsum]
  simp only [unitSeries, unitSource, shift, atom]
  split_ifs <;> simp_all

theorem unit_le_area {H : Array2} (hH : Solves H areaSource)
    (h0 : ∀ n, H 0 n = unitSeries 0 n) : ∀ k n, unitSeries k n ≤ H k n := by
  apply comparison unit_solves hH (fun n => (h0 n).ge)
  intro k n hk
  simp only [unitSource, areaSource, atom, shift]
  split_ifs <;> omega

theorem unit_error_le_product {K P : Array2} (hK : Solves K errorSource)
    (hP : Solves P productSource) (h0K : ∀ n, K 0 n = 0)
    (h0P : ∀ n, P 0 n = unitSeries 0 n) :
    ∀ k n, unitSeries k n + K k n ≤ P k n := by
  apply comparison (solves_add unit_solves hK) hP
  · intro n
    simp [plus, h0K, h0P]
  · intro k n hk
    simp only [plus, unitSource, errorSource, productSource, atom, shift]
    split_ifs <;> omega

/-- The exact identity 2 H + K = P + 1 + q K holds coefficient by coefficient. -/
theorem area_error_identity {H K P : Array2} (hH : Solves H areaSource)
    (hK : Solves K errorSource) (hP : Solves P productSource)
    (h0H : ∀ n, H 0 n = unitSeries 0 n) (h0K : ∀ n, K 0 n = 0)
    (h0P : ∀ n, P 0 n = unitSeries 0 n) (k n : ℕ) :
    2 * H k n + K k n = P k n + unitSeries k n + shift (K k) 1 n := by
  have hl := solves_add (solves_add hH hH) hK
  have hr := solves_add (solves_add hP unit_solves) (solves_shift hK 1)
  have hl' : Solves (plus (plus H H) K)
      (plus (plus productSource unitSource) (shiftRows errorSource 1)) := by
    intro k n hk
    rw [hl k n hk]
    congr 1
    simp only [plus, shiftRows, productSource, unitSource, areaSource, errorSource, shift, atom]
    split_ifs <;> omega
  have h := unique hl' hr (by
    intro i
    simp [plus, shiftRows, shift, h0H, h0P, h0K])
  simpa [plus, shiftRows, two_mul] using congrFun (congrFun h k) n

end LConvexCoefficients

end

section

open scoped BigOperators
namespace LConvexEquation

open OMA.S_oeis_a126764 LConvexCoefficients

abbrev R := PowerSeries ℤ

/-- Coefficients after multiplying by (1-t)⁻². -/
noncomputable def triangle (v : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (k+1), ((k - j + 1 : ℕ) : R) * v j

lemma triangle_succ (v : ℕ → R) (k : ℕ) :
    triangle v (k+1) = triangle v k + ∑ j ∈ Finset.range (k+2), v j := by
  unfold triangle
  rw [Finset.sum_range_succ (n := k+1), Finset.sum_range_succ (f:=v) (n := k+1)]
  have hsplit :
      ∑ j ∈ Finset.range (k+1), ((k+1-j+1 : ℕ):R)*v j =
      ∑ j ∈ Finset.range (k+1), (((k-j+1 : ℕ):R)*v j + v j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show k+1-j+1 = (k-j+1)+1 by omega, Nat.cast_add_one, add_mul, one_mul]
  rw [hsplit, Finset.sum_add_distrib]
  simp
  <;> abel

lemma triangle_diff (v : ℕ → R) (k : ℕ) :
    triangle v (k+2) - 2*triangle v (k+1) + triangle v k = v (k+2) := by
  rw [triangle_succ v (k+1), triangle_succ v k, Finset.sum_range_succ (f:=v) (n:=k+2)]
  ring

noncomputable def delay (v : ℕ → R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | k+2 => triangle v k

lemma delay_diff (v : ℕ → R) (k : ℕ) :
    delay v (k+2) - 2*delay v (k+1) + delay v k = v k := by
  rcases k with _ | _ | k
  · simp [delay, triangle]
  · simp [delay, triangle, Finset.sum_range_succ]
    <;> ring
  · exact triangle_diff v k

noncomputable def shiftedH (j : ℕ) : R := PowerSeries.X ^ j * areaH j

noncomputable def candidate (k : ℕ) : R :=
  triangle shiftedH k + PowerSeries.X * delay shiftedH k - (k : R)

theorem candidate_diff (k : ℕ) :
    candidate (k+2) - 2*candidate (k+1) + candidate k =
      shiftedH (k+2) + PowerSeries.X * shiftedH k := by
  unfold candidate
  push_cast
  linear_combination triangle_diff shiftedH k + PowerSeries.X * delay_diff shiftedH k

theorem areaH_eq_candidate (k : ℕ) : areaH k = candidate k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [candidate, triangle, shiftedH, delay, areaH]
  | one =>
    have hg := one_sub_X_pow_mul_areaGeom (j:=1) (by omega)
    simp [candidate, triangle, shiftedH, delay, areaH, areaNumerator, areaDenomInv,
      Finset.sum_range_succ] at hg ⊢
    linear_combination hg
  | more k h0 h1 =>
    have hg := areaH_recurrence k
    have ha := candidate_diff k
    simp only [shiftedH, ← mul_assoc] at ha
    rw [← h1, ← h0] at ha
    linear_combination hg - ha

lemma delay_eq (v : ℕ → R) (k : ℕ) :
    delay v k = ∑ j ∈ Finset.range k, ((k-j-1 : ℕ):R)*v j := by
  rcases k with _ | _ | k
  · simp [delay]
  · simp [delay]
  · rw [Finset.sum_range_succ (n:=k+1)]
    simp only [delay, triangle]
    rw [show k+2-(k+1)-1 = 0 by omega, Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show k+2-j-1 = k-j+1 by omega]

lemma areaH_sum (k : ℕ) :
    areaH k = shiftedH k + (∑ j ∈ Finset.range k,
      (((k-j+1 : ℕ):R)*shiftedH j +
      ((k-j-1 : ℕ):R)*(PowerSeries.X ^ (j+1)*areaH j))) - (k:R) := by
  calc areaH k = candidate k := areaH_eq_candidate k
       _ = _ := by
         unfold candidate triangle
         rw [Finset.sum_range_succ, delay_eq, Finset.mul_sum, Finset.sum_add_distrib]
         simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, one_mul]
         congr 1
         rw [add_comm _ (shiftedH k), add_assoc]
         congr 2
         apply Finset.sum_congr rfl
         intro j _
         unfold shiftedH
         rw [pow_succ]
         ring

noncomputable def H : Array2 := fun k n => PowerSeries.coeff n (areaH k)

theorem areaH_solves : Solves H areaSource := by
  intro k n hk
  unfold H step areaSource
  rw [areaH_sum k, map_sub, map_add, map_sum]
  have hshift (j d : ℕ) :
      PowerSeries.coeff n (PowerSeries.X ^ d * areaH j) =
        shift (fun m => PowerSeries.coeff m (areaH j)) d n := by
    simp [PowerSeries.coeff_X_pow_mul', shift]
  rw [show PowerSeries.coeff n (shiftedH k) = _ from hshift k k]
  have hcast (b : ℕ) : (b:R) = PowerSeries.C (b:ℤ) := (map_natCast _ _).symm
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_add, shiftedH, hcast (k-j+1), hcast (k-j-1), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, hshift, hshift]
  · rw [hcast k, PowerSeries.coeff_C]
    simp [atom]

end LConvexEquation

end

section

open LConvexCoefficients

namespace LConvexSeries

/-- The update for a prescribed constant row and additive source. -/
def update (initial : ℕ → ℤ) (s f : Array2) : Array2 := fun k n =>
  if k = 0 then initial n else step f k n + s k n

theorem step_local {f g : Array2} {k n : ℕ} (hk : 0 < k)
    (h : ∀ i m, i+m < k+n → f i m = g i m) : step f k n = step g k n := by
  unfold step
  congr 1
  · unfold shift
    split
    · apply h
      omega
    · rfl
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hx (d : ℕ) : shift (f j) d n = shift (g j) d n := by
      unfold shift
      split
      · apply h
        omega
      · rfl
    rw [hx, hx]

def iterate (initial : ℕ → ℤ) (s : Array2) : ℕ → Array2
  | 0 => fun _ _ => 0
  | m+1 => update initial s (iterate initial s m)

theorem stabilizes (initial : ℕ → ℤ) (s : Array2) (l : ℕ) :
    ∀ k n, k+n = l → ∀ i j, l < i → l < j →
      iterate initial s i k n = iterate initial s j k n := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro k n hkn i j hi hj
    rcases i with _ | i
    · omega
    rcases j with _ | j
    · omega
    simp only [iterate, update]
    split
    · rfl
    · rename_i hk
      congr 1
      apply step_local (by omega)
      intro a b hlt
      apply ih (a+b) (by omega) a b rfl <;> omega

def solution (initial : ℕ → ℤ) (s : Array2) : Array2 := fun k n =>
  iterate initial s (k+n+1) k n

theorem solution_zero (initial : ℕ → ℤ) (s : Array2) (n : ℕ) :
    solution initial s 0 n = initial n := by simp [solution, iterate, update]

theorem solution_solves (initial : ℕ → ℤ) (s : Array2) :
    Solves (solution initial s) s := by
  intro k n hk
  rw [solution, iterate, update, if_neg (by omega)]
  congr 1
  apply step_local hk
  intro a b hlt
  exact stabilizes _ _ _ _ _ rfl _ _ hlt (by omega)

def P : Array2 := solution (unitSeries 0) productSource
def K : Array2 := solution (fun _ => 0) errorSource

theorem H_zero (n : ℕ) : LConvexEquation.H 0 n = unitSeries 0 n := by
  simp [LConvexEquation.H, OMA.S_oeis_a126764.areaH, PowerSeries.coeff_one, unitSeries]

/-- All comparisons and the exact decomposition hold for the area recurrence itself. -/
theorem area_decomposition (k n : ℕ) :
    let H := LConvexEquation.H
    unitSeries k n ≤ H k n ∧ H k n ≤ P k n ∧
      0 ≤ K k n ∧ unitSeries k n + K k n ≤ P k n ∧
      2*H k n + K k n = P k n + unitSeries k n + shift (K k) 1 n := by
  dsimp only
  have hP := solution_solves (unitSeries 0) productSource
  have hK := solution_solves (fun _ => 0) errorSource
  have h0P := solution_zero (unitSeries 0) productSource
  have h0K := solution_zero (fun _ => 0) errorSource
  have hH := LConvexEquation.areaH_solves
  exact ⟨unit_le_area hH H_zero k n,
    area_le_product hH hP (fun n => (H_zero n).trans (h0P n).symm) k n,
    zero_le_error hK h0K k n, unit_error_le_product hK hP h0K h0P k n,
    area_error_identity hH hK hP H_zero h0K h0P k n⟩

end LConvexSeries

end

section

open scoped PowerSeries.WithPiTopology BigOperators
open OMA.S_oeis_a126764 LConvexCoefficients LConvexSeries
open LConvexEquation (R)
namespace LConvexDiagonal

abbrev R2 := PowerSeries R

noncomputable def pack (f : Array2) : R2 :=
  PowerSeries.mk fun k => PowerSeries.mk (f k)

noncomputable def F : R2 := PowerSeries.mk fun i =>
  ((i+1:ℕ):R) + ((i-1:ℕ):R) * PowerSeries.X

private lemma coeff_shift (v : ℕ → ℤ) (j n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X:R)^j * PowerSeries.mk v) = shift v j n := by
  simp [PowerSeries.coeff_X_pow_mul', shift]

private lemma cast_coeff (b n : ℕ) (g : R) :
    PowerSeries.coeff n ((b:R)*g) = (b:ℤ)*PowerSeries.coeff n g := by
  rw [← map_natCast (PowerSeries.C : ℤ →+* R) b, PowerSeries.coeff_C_mul]

theorem coeff_step (f : Array2) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff k
      (PowerSeries.rescale PowerSeries.X (pack f) * F)) = step f k n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ k, map_sum,
    Finset.sum_range_succ]
  simp only [PowerSeries.coeff_rescale, pack, F, PowerSeries.coeff_mk]
  have h (j i : ℕ) :
      PowerSeries.coeff n ((PowerSeries.X^j * PowerSeries.mk (f j)) *
        (((i+1:ℕ):R) + ((i-1:ℕ):R)*PowerSeries.X)) =
      ((i+1:ℕ):ℤ)*shift (f j) j n + ((i-1:ℕ):ℤ)*shift (f j) (j+1) n := by
    rw [show (PowerSeries.X^j * PowerSeries.mk (f j)) *
        (((i+1:ℕ):R) + ((i-1:ℕ):R)*PowerSeries.X) =
      ((i+1:ℕ):R)*(PowerSeries.X^j*PowerSeries.mk (f j)) +
      ((i-1:ℕ):R)*(PowerSeries.X^(j+1)*PowerSeries.mk (f j)) by rw [pow_succ]; ring]
    rw [map_add, cast_coeff, cast_coeff, coeff_shift, coeff_shift]
  simp only [h]
  unfold step
  simp [add_comm]

/-- The uniquely constructed comparison series solves the homogeneous product equation. -/
theorem product_equation :
    pack P = PowerSeries.rescale PowerSeries.X (pack P) * F := by
  ext k n
  rw [coeff_step]
  simp only [pack, PowerSeries.coeff_mk]
  by_cases hk : k = 0
  · simp [hk, step, shift]
  · simpa [P, productSource] using solution_solves (unitSeries 0) productSource k n (by omega)

private lemma coeff_F (k : ℕ) :
    PowerSeries.coeff k F = ((k+1:ℕ):R) + ((k-1:ℕ):R)*PowerSeries.X := by simp [F]

/-- The transfer factor is (1+q t²)/(1−t)². -/
theorem factor_identity :
    (1-(PowerSeries.X:R2))^2 * F = 1 + PowerSeries.C PowerSeries.X * PowerSeries.X^2 := by
  have h : (1-(PowerSeries.X:R2))^2 * F =
      F - 2 * (PowerSeries.X*F) + PowerSeries.X^2 * F := by ring
  rw [h]
  ext k : 1
  rw [two_mul, map_add, map_sub, map_add, map_add]
  simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul_X_pow, coeff_F,
    PowerSeries.coeff_one]
  rcases k with _ | _ | k
  · norm_num [coeff_F]
  · norm_num [PowerSeries.coeff_succ_X_mul, coeff_F]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_F]
    rcases k with _ | k
    · norm_num [coeff_F]
      ring
    · simp
      ring

/-- Substituting t=q^m gives a homomorphism for every positive m. -/
noncomputable def diag (m : ℕ) : R2 →+* R :=
  PowerSeries.eval₂Hom (φ:=RingHom.id R) continuous_id
    (a := (PowerSeries.X:R)^(m+1))
    (by rw [pow_succ]; exact PowerSeries.HasEval.X.mul_left _)

@[simp] theorem diag_X (m : ℕ) : diag m PowerSeries.X = (PowerSeries.X:R)^(m+1) := by
  simp [diag, PowerSeries.coe_eval₂Hom]

@[simp] theorem diag_C (m : ℕ) (g : R) : diag m (PowerSeries.C g) = g := by
  simp [diag, PowerSeries.coe_eval₂Hom]

theorem diag_sum (m : ℕ) (f : R2) :
    HasSum (fun j => PowerSeries.coeff j f * ((PowerSeries.X:R)^(m+1))^j) (diag m f) := by
  simpa only [diag, PowerSeries.coe_eval₂Hom, RingHom.id_apply] using PowerSeries.hasSum_eval₂ (φ:=RingHom.id R) (a:=(PowerSeries.X:R)^(m+1)) continuous_id
    (by rw [pow_succ]; exact PowerSeries.HasEval.X.mul_left _) f

theorem diag_rescale (m : ℕ) (f : R2) :
    diag m (PowerSeries.rescale PowerSeries.X f) = diag (m+1) f := by
  apply HasSum.unique (diag_sum _ _)
  apply (diag_sum (m+1) f).congr_fun
  intro j
  rw [PowerSeries.coeff_rescale, pow_succ (n:=m+1), mul_pow]
  ring

noncomputable def partFactor (m : ℕ) : R :=
  (1 + (PowerSeries.X:R)^(2*m+3)) * areaGeom (m+1)^2

theorem diag_F (m : ℕ) : diag m F = partFactor m := by
  have h := congrArg (diag m) factor_identity
  simp only [map_mul, map_pow, map_sub, map_one, map_add, diag_X, diag_C] at h
  have hg := one_sub_X_pow_mul_areaGeom (j:=m+1) (by omega)
  have he : (PowerSeries.X:R) * (PowerSeries.X^(m+1))^2 = PowerSeries.X^(2*m+3) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  rw [he] at h
  calc diag m F = ((1-(PowerSeries.X:R)^(m+1))*areaGeom (m+1))^2 * diag m F := by rw [hg]; ring
       _ = ((1-(PowerSeries.X:R)^(m+1))^2 * diag m F) * areaGeom (m+1)^2 := by ring
       _ = partFactor m := by rw [h]; rfl

theorem diag_P_succ (m : ℕ) : diag m (pack P) = partFactor m * diag (m+1) (pack P) := by
  calc diag m (pack P) = diag m (PowerSeries.rescale PowerSeries.X (pack P)*F) :=
         congrArg _ product_equation
       _ = _ := by rw [map_mul, diag_rescale, diag_F, mul_comm]

theorem diag_coeff (m n : ℕ) (f : Array2) :
    PowerSeries.coeff n (diag m (pack f)) =
      ∑ j ∈ Finset.range (n+1), shift (f j) ((m+1)*j) n := by
  have h := (diag_sum m (pack f)).map (PowerSeries.coeff n)
    (PowerSeries.WithPiTopology.continuous_coeff ℤ n)
  have hs : HasSum (fun j => shift (f j) ((m+1)*j) n)
      (PowerSeries.coeff n (diag m (pack f))) := by
    apply h.congr_fun
    intro j
    simp only [Function.comp_def, pack, PowerSeries.coeff_mk, ← pow_mul, mul_comm _ (PowerSeries.X^_)]
    rw [coeff_shift]
  rw [← hs.tsum_eq, tsum_eq_sum]
  intro j hj
  have hlt : n < j := by simpa using hj
  have hle : j ≤ (m+1)*j := by rw [Nat.add_mul]; omega
  simp [shift, show ¬(m+1)*j ≤ n by omega]

theorem diag_P_stable {n m : ℕ} (hn : n ≤ m) :
    PowerSeries.coeff n (diag m (pack P)) = PowerSeries.coeff n (1:R) := by
  rw [diag_coeff, Finset.sum_eq_single 0]
  · simp [P, solution_zero, unitSeries, shift, PowerSeries.coeff_one]
  · intro j _ hj
    have hle : m+1 ≤ (m+1)*j := by
      simpa using Nat.mul_le_mul_left (m+1) (show 1 ≤ j by omega)
    simp [shift, show ¬(m+1)*j ≤ n by omega]
  · simp

/-- All factors after the nth one contribute only their constant term through degree n. -/
theorem diag_P_prod (k : ℕ) :
    diag 0 (pack P) = (∏ j ∈ Finset.range k, partFactor j) * diag k (pack P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc diag 0 (pack P) = (∏ j ∈ Finset.range k, partFactor j) * diag k (pack P) := ih
         _ = _ := by
           rw [Finset.prod_range_succ, diag_P_succ k]
           ring

theorem diag_P_finite (n : ℕ) :
    PowerSeries.coeff n (diag 0 (pack P)) =
      PowerSeries.coeff n (∏ j ∈ Finset.range n, partFactor j) := by
  rw [diag_P_prod n, PowerSeries.coeff_mul]
  calc
   _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
       PowerSeries.coeff p.1 (∏ j ∈ Finset.range n, partFactor j) *
       PowerSeries.coeff p.2 (1:R) := by
       apply Finset.sum_congr rfl
       intro p hp
       have he : p.1+p.2=n := by simpa using hp
       rw [diag_P_stable (show p.2 ≤ n by omega)]
   _ = _ := by rw [← PowerSeries.coeff_mul, mul_one]

end LConvexDiagonal

end

section

open LConvexEquation (R)
open OMA.S_oeis_a126764 LConvexDiagonal
open scoped BigOperators
namespace LConvexBounds

def Pos (f : R) : Prop := ∀ n, 0 ≤ PowerSeries.coeff n f
def CoeffLE (f g : R) : Prop := ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g

theorem pos_one : Pos 1 := by simp [Pos, PowerSeries.coeff_one]; intros; split <;> omega
theorem pos_zero : Pos 0 := by simp [Pos]

theorem pos_add {f g : R} (hf : Pos f) (hg : Pos g) : Pos (f+g) := by
  intro n
  simpa using add_nonneg (hf n) (hg n)

theorem pos_mul {f g : R} (hf : Pos f) (hg : Pos g) : Pos (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf _) (hg _)

theorem le_iff_pos (f g : R) : CoeffLE f g ↔ Pos (g-f) := by
  simp [CoeffLE, Pos]

theorem mul_le_left {f g h : R} (hl : CoeffLE f g) (hp : Pos h) : CoeffLE (h*f) (h*g) := by
  rw [le_iff_pos, ← mul_sub]
  exact pos_mul hp ((le_iff_pos _ _).mp hl)

theorem add_le {f g h l : R} (h₁ : CoeffLE f g) (h₂ : CoeffLE h l) : CoeffLE (f+h) (g+l) := by
  intro n
  simpa using add_le_add (h₁ n) (h₂ n)

theorem geom_pos (k : ℕ) : Pos (areaGeom k) := by
  intro n
  simp only [areaGeom, PowerSeries.coeff_mk]
  split <;> omega

theorem Xpow_pos (k : ℕ) : Pos ((PowerSeries.X:R)^k) := by
  intro n
  rw [PowerSeries.coeff_X_pow]
  split <;> omega

theorem denom_pos (k : ℕ) : Pos (areaDenomInv k) := by
  induction k with
  | zero => exact pos_one
  | succ k ih => rw [areaDenomInv_succ]; exact pos_mul ih (geom_pos _)

theorem denom_diff (k : ℕ) :
    areaDenomInv (k+1) - areaDenomInv k =
      (PowerSeries.X:R)^(k+1)*areaDenomInv (k+1) := by
  rw [areaDenomInv_succ]
  have hg := one_sub_X_pow_mul_areaGeom (j:=k+1) (by omega)
  linear_combination (areaDenomInv k) * hg

theorem denom_mono {i j : ℕ} (hij : i ≤ j) : CoeffLE (areaDenomInv i) (areaDenomInv j) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro n
    apply (ih n).trans
    have h := pos_mul (Xpow_pos (j+1)) (denom_pos (j+1)) n
    rwa [← denom_diff, map_sub, sub_nonneg] at h

noncomputable def D : R :=
  PowerSeries.mk (fun n => PowerSeries.coeff n (areaDenomInv n))

theorem D_stable {n k : ℕ} (h : n ≤ k) :
    PowerSeries.coeff n D = PowerSeries.coeff n (areaDenomInv k) := by
  induction k, h using Nat.le_induction with
  | base => simp [D]
  | succ k hk ih =>
    rw [ih]
    have he := congrArg (PowerSeries.coeff n) (denom_diff k)
    simp only [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (show ¬k+1 ≤ n by omega),
      sub_eq_zero] at he
    exact he.symm

theorem D_pos : Pos D := by intro n; rw [D_stable (le_refl n)]; exact denom_pos _ _

theorem denom_le_D (k : ℕ) : CoeffLE (areaDenomInv k) D := by
  intro n
  rw [D_stable (Nat.le_max_left n k)]
  exact denom_mono (Nat.le_max_right _ _) n

/-- Multiplication by 1−q removes the unrestricted part of size one. -/
theorem one_sub_X_D_pos : Pos ((1-(PowerSeries.X:R))*D) := by
  have hpos (k : ℕ) : Pos ((1-(PowerSeries.X:R))*areaDenomInv (k+1)) := by
    induction k with
    | zero =>
      have hg := one_sub_X_pow_mul_areaGeom (j:=1) (by omega)
      simpa [areaDenomInv, pow_one] using (show Pos ((1-(PowerSeries.X:R)^1)*areaGeom 1) by rw [hg]; exact pos_one)
    | succ k ih =>
      rw [areaDenomInv_succ (k+1), ← mul_assoc]
      exact pos_mul ih (geom_pos _)
  intro n
  have hp := hpos n n
  rcases n with _ | n
  · simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero]
    exact D_pos 0
  · simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at hp ⊢
    rw [D_stable (show n+1 ≤ n+2 by omega), D_stable (show n ≤ n+2 by omega)]
    exact hp


private theorem telescope (k l : ℕ) :
    areaDenomInv (k+l) - areaDenomInv k =
    ∑ j ∈ Finset.range l, (PowerSeries.X:R)^(k+j+1)*areaDenomInv (k+j+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ← ih, ← denom_diff]
    simp only [← Nat.add_assoc]
    abel

theorem geom_one_mul_coeff (f : R) (n : ℕ) :
    PowerSeries.coeff n (areaGeom 1*f) =
      ∑ j ∈ Finset.range (n+1), PowerSeries.coeff (n-j) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n]
  simp [areaGeom]

/-- The generating series for partitions containing a part larger than k is
bounded by deleting their largest part. The proof telescopes the finite products. -/
theorem omitted_le (k : ℕ) :
    CoeffLE (D-areaDenomInv k) ((PowerSeries.X:R)^(k+1) * (areaGeom 1 * D)) := by
  intro n
  rw [map_sub, PowerSeries.coeff_X_pow_mul']
  by_cases h : k+1 ≤ n
  · rw [if_pos h, D_stable (le_refl n)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have he := congrArg (PowerSeries.coeff (k+1+d)) (telescope k (d+1))
    rw [show k+(d+1)=k+1+d by omega, map_sub, map_sum] at he
    rw [he, geom_one_mul_coeff, show k+1+d-(k+1)=d by omega]
    apply Finset.sum_le_sum
    intro j hj
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by have := Finset.mem_range.mp hj; omega),
      show k+1+d-(k+j+1)=d-j by omega]
    exact denom_le_D _ _
  · rw [if_neg h, D_stable (show n ≤ k by omega), sub_self]

end LConvexBounds

end

section

open LConvexEquation (R)
open LConvexCoefficients LConvexDiagonal LConvexBounds
open OMA.S_oeis_a126764
open scoped BigOperators
namespace LConvexCount

abbrev P := LConvexSeries.P
abbrev K := LConvexSeries.K
noncomputable abbrev H := LConvexEquation.H

noncomputable def row (f : Array2) (k : ℕ) : R := PowerSeries.mk (f k)
noncomputable def table (seq : ℕ → R) : Array2 := fun k n => PowerSeries.coeff n (seq k)

theorem pack_table (v : ℕ → R) : pack (table v) = PowerSeries.mk v := by
  ext k n
  simp [pack, table]

theorem row_H (k : ℕ) : row H k = areaH k := by
  ext n
  simp [row, H, LConvexEquation.H]

theorem mono_diag {f g : Array2} (m : ℕ) (h : ∀ k n, f k n ≤ g k n) :
    CoeffLE (diag m (pack f)) (diag m (pack g)) := by
  intro n
  rw [diag_coeff, diag_coeff]
  apply Finset.sum_le_sum
  intro j _
  unfold shift
  split <;> simp_all

theorem mono_diag_rows {f g : ℕ → R} (m : ℕ) (h : ∀ k, CoeffLE (f k) (g k)) :
    CoeffLE (diag m (PowerSeries.mk f)) (diag m (PowerSeries.mk g)) := by
  rw [← pack_table, ← pack_table]
  exact mono_diag _ h

private theorem pack_unit : pack unitSeries = 1 := by
  ext k n
  simp only [pack, PowerSeries.coeff_mk, PowerSeries.coeff_one, unitSeries]
  split_ifs <;> simp_all [PowerSeries.coeff_one]

theorem pos_P (k n : ℕ) : 0 ≤ P k n := by
  have h := LConvexSeries.area_decomposition k n
  have h0 : 0 ≤ unitSeries k n := by unfold unitSeries; split <;> omega
  exact h0.trans (h.1.trans h.2.1)

theorem pos_H (k : ℕ) : Pos (areaH k) := by
  intro n
  have h := LConvexSeries.area_decomposition k n
  have h0 : 0 ≤ unitSeries k n := by unfold unitSeries; split <;> omega
  exact h0.trans h.1

theorem P_diag_ge_one (m : ℕ) : CoeffLE 1 (diag m (pack P)) := by
  have h := mono_diag (f:=unitSeries) (g:=P) m
    (fun k n => (LConvexSeries.area_decomposition k n).1.trans (LConvexSeries.area_decomposition k n).2.1)
  simpa [pack_unit] using h

theorem pos_diag_P (m : ℕ) : Pos (diag m (pack P)) :=
  fun n => (pos_one n).trans (P_diag_ge_one m n)

theorem pos_diag_K (m : ℕ) : Pos (diag m (pack K)) := by
  have h := mono_diag (f:= fun _ _ => 0) (g:=K) m (fun k n =>
    (LConvexSeries.area_decomposition k n).2.2.1)
  have hz : pack (fun _ _ => 0) = 0 := by ext k n; simp [pack]
  simpa only [Pos, CoeffLE, hz, map_zero] using h

theorem K_le_P (m : ℕ) : CoeffLE (diag m (pack K)) (diag m (pack P)) := by
  apply mono_diag
  intro k n
  have h := (LConvexSeries.area_decomposition k n).2.2.2.1
  have h0 : 0 ≤ unitSeries k n := by unfold unitSeries; split <;> omega
  change LConvexSeries.K k n ≤ LConvexSeries.P k n
  omega

theorem diagonal_identity :
    2*diag 0 (pack H) + diag 0 (pack K) =
      diag 0 (pack P) + 1 + PowerSeries.X * diag 0 (pack K) := by
  have he : 2*pack H + pack K =
      pack P + 1 + PowerSeries.C PowerSeries.X * pack K := by
    rw [← pack_unit]
    ext k n
    rw [two_mul]
    simp only [map_add, PowerSeries.coeff_C_mul, pack, PowerSeries.coeff_mk]
    have hs : PowerSeries.coeff n (PowerSeries.X * PowerSeries.mk (K k)) =
        shift (K k) 1 n := by
      rw [← pow_one (PowerSeries.X:R), PowerSeries.coeff_X_pow_mul']
      simp [shift]
    rw [hs]
    simpa [two_mul] using (LConvexSeries.area_decomposition k n).2.2.2.2
  simpa only [map_add, map_mul, map_ofNat, map_one, diag_C] using congrArg (diag 0) he

noncomputable def Arow (k : ℕ) : R :=
  if k=0 then 0 else areaH k * areaDenomInv (k-1)
noncomputable def Erow (k : ℕ) : R :=
  if k=0 then 0 else areaH k * (D-areaDenomInv (k-1))

noncomputable def A : R := 1 + diag 0 (PowerSeries.mk Arow)
noncomputable def E : R := diag 0 (PowerSeries.mk Erow)
noncomputable def B : R := D*diag 0 (pack P)

theorem A_coeff (n : ℕ) : PowerSeries.coeff n A = areaSeriesCoeff n := by
  rw [A, map_add, PowerSeries.coeff_one, ← pack_table, diag_coeff, areaSeriesCoeff_via_H,
    Finset.sum_range_succ']
  simp only [Nat.zero_add, one_mul]
  have h0 : shift (table Arow 0) 0 n = 0 := by simp [shift, table, Arow]
  rw [h0, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  simp [shift, table, Arow, show j+1 ≤ n by omega]

theorem area_cutoff_identity :
    A+E = 1 + D*(diag 0 (pack H)-1) := by
  have h : PowerSeries.mk Arow + PowerSeries.mk Erow =
      PowerSeries.C D * (pack H - 1) := by
    ext k : 1
    rw [map_add, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk, pack]
    change Arow k + Erow k = D * (row H k - _)
    rw [row_H]
    by_cases hk : k=0
    · simp [hk, Arow, Erow, areaH]
    · simp [Arow, Erow, hk]; ring
  unfold A E
  rw [add_assoc, ← map_add, h, map_mul, map_sub, map_one, diag_C]

theorem pos_E : Pos E := by
  have hrow (k : ℕ) : Pos (Erow k) := by
    unfold Erow
    split
    · exact pos_zero
    · exact pos_mul (pos_H k) ((le_iff_pos _ _).mp (denom_le_D _))
  have hle := mono_diag_rows (f:=fun _ => (0:R)) (g:=Erow) 0 (fun k n =>
    (by simpa only [map_zero] using hrow k n))
  have hz : (PowerSeries.mk (fun _ => (0:R))) = 0 := by ext k : 1; simp
  simpa only [E, Pos, CoeffLE, hz, map_zero] using hle

theorem error_bound :
    CoeffLE E ((D*areaGeom 1) * diag 1 (pack P)) := by
  have hle (k : ℕ) : CoeffLE (Erow k) ((D*areaGeom 1) * (PowerSeries.X^k * areaH k)) := by
    cases k with
    | zero =>
      have hp := pos_mul (pos_mul D_pos (geom_pos 1)) (pos_mul (Xpow_pos 0) (pos_H 0))
      intro n
      simpa [Erow] using hp n
    | succ k =>
      have h := mul_le_left (omitted_le k) (pos_H (k+1))
      simp only [Erow, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
      convert h using 1 <;> ring
  have hb := mono_diag_rows 0 hle
  have he : PowerSeries.mk (fun k => D * areaGeom 1 * (PowerSeries.X^k * areaH k)) =
      PowerSeries.C (D*areaGeom 1) * PowerSeries.rescale PowerSeries.X (pack H) := by
    ext k : 1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    congr 2
    simp only [pack, PowerSeries.coeff_mk]
    exact (row_H k).symm
  rw [he, map_mul, diag_rescale, diag_C] at hb
  have hh := mono_diag (f:=H) (g:=P) 1 (fun k n => (LConvexSeries.area_decomposition k n).2.1)
  exact fun n => (hb n).trans (mul_le_left hh (pos_mul D_pos (geom_pos _)) n)

theorem DeltaB_eq :
    (1-(PowerSeries.X:R))*B =
      (1+PowerSeries.X^3)*(D*areaGeom 1*diag 1 (pack P)) := by
  unfold B
  rw [diag_P_succ 0, partFactor]
  have hg : (1-(PowerSeries.X:R))*areaGeom 1 = 1 := by
    simpa using one_sub_X_pow_mul_areaGeom (j:=1) (by omega)
  norm_num only [Nat.reduceAdd, Nat.reduceMul]
  linear_combination (1+PowerSeries.X^3)*D*areaGeom 1*diag 1 (pack P)*hg

theorem E_le_DeltaB : CoeffLE E ((1-(PowerSeries.X:R))*B) := by
  rw [DeltaB_eq, add_mul, one_mul]
  intro n
  rw [map_add]
  apply (error_bound n).trans
  apply le_add_of_nonneg_right
  exact pos_mul (Xpow_pos 3) (pos_mul (pos_mul D_pos (geom_pos _)) (pos_diag_P 1)) n

private theorem geom_one_ge_one : CoeffLE 1 (areaGeom 1) := by
  intro n
  simp [areaGeom, PowerSeries.coeff_one]
  split <;> omega

theorem D_le_DeltaB : CoeffLE D ((1-(PowerSeries.X:R))*B) := by
  rw [DeltaB_eq, add_mul, one_mul]
  intro n
  rw [map_add]
  have hg := mul_le_left geom_one_ge_one D_pos n
  have hp := mul_le_left (P_diag_ge_one 1) (pos_mul D_pos (geom_pos 1)) n
  simp only [mul_one] at hg hp
  apply (hg.trans hp).trans
  apply le_add_of_nonneg_right
  exact pos_mul (Xpow_pos 3) (pos_mul (pos_mul D_pos (geom_pos _)) (pos_diag_P 1)) n

theorem discrepancy_identity :
    B - 2*A + 2 = D + ((1-(PowerSeries.X:R))*D)*diag 0 (pack K) + 2*E := by
  unfold B
  linear_combination -(D)*diagonal_identity - 2*area_cutoff_identity

theorem discrepancy (n : ℕ) :
    0 ≤ PowerSeries.coeff (n+1) B - 2*areaSeriesCoeff (n+1) ∧
    PowerSeries.coeff (n+1) B - 2*areaSeriesCoeff (n+1) ≤
      4*(PowerSeries.coeff (n+1) B - PowerSeries.coeff n B) := by
  have he := congrArg (PowerSeries.coeff (n+1)) discrepancy_identity
  have hconst : PowerSeries.coeff (n+1) (2:R) = 0 := by
    rw [show (2:R) = 1+1 by norm_num, map_add]; simp [PowerSeries.coeff_one]
  simp only [two_mul, map_add, map_sub, hconst, add_zero, A_coeff] at he
  have hp := pos_mul one_sub_X_D_pos (pos_diag_K 0) (n+1)
  have hu := mul_le_left (K_le_P 0) one_sub_X_D_pos (n+1)
  have hE := E_le_DeltaB (n+1)
  have hd := D_le_DeltaB (n+1)
  have hx : (1-(PowerSeries.X:R))*D*diag 0 (pack P) = (1-PowerSeries.X)*B := by unfold B; ring
  rw [hx] at hu
  have hdif : PowerSeries.coeff (n+1) ((1-(PowerSeries.X:R))*B) =
      PowerSeries.coeff (n+1) B - PowerSeries.coeff n B := by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
  rw [hdif] at hu hE hd
  constructor
  · linarith [D_pos (n+1), pos_E (n+1)]
  · linarith

end LConvexCount

end

section

open Filter Topology

namespace LConvexAnalytic

/-- A coefficient model with polynomial and stretched-exponential factors. -/
noncomputable def model (c s k : ℝ) (n : ℕ) : ℝ :=
  c * (n : ℝ) ^ s * Real.exp (k * Real.sqrt n)

private theorem tendsto_cast_succ_ratio :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hx)
  refine (show Tendsto (fun n : ℕ => 1 - (((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) by
    simpa using h).congr ?_
  intro n
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]
  ring

private theorem tendsto_sqrt_sub_sqrt_succ :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hx' : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum := hx.atTop_add_atTop hx'
  have h := tendsto_inv_atTop_zero.comp hsum
  refine (show Tendsto (fun n : ℕ => -(Real.sqrt (n : ℝ) +
      Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) by simpa using h.neg).congr ?_
  intro n
  have hpos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) + 1) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (by positivity))
  rw [← one_div, ← neg_div]
  apply (div_eq_iff hpos.ne').2
  rw [sub_mul, mul_add, mul_add, ← sq, ← sq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  ring

/-- Consecutive terms of the model have ratio tending to one. -/
theorem model_consecutive_ratio {c : ℝ} (hc : 0 < c) (s k : ℝ) :
    Tendsto (fun n : ℕ => model c s k n / model c s k (n + 1)) atTop (𝓝 1) := by
  have hp := (Real.continuousAt_rpow_const (x := (1 : ℝ)) (q := s)
    (Or.inl one_ne_zero)).tendsto.comp tendsto_cast_succ_ratio
  have he := Real.tendsto_exp_nhds_zero_nhds_one.comp
    (show Tendsto (fun n : ℕ => k * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) + 1)))
      atTop (𝓝 0) by simpa using tendsto_sqrt_sub_sqrt_succ.const_mul k)
  have h := hp.mul he
  simp only [Real.one_rpow, one_mul] at h
  refine h.congr ?_
  intro n
  dsimp [Function.comp_def, model]
  rw [Nat.cast_add, Nat.cast_one, Real.div_rpow (by positivity) (by positivity),
    mul_sub, Real.exp_sub]
  have hpow : ((n : ℝ) + 1) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hexp : Real.exp (k * Real.sqrt ((n : ℝ) + 1)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hc.ne', hpow, hexp]

/-- The coefficient comparison reduces the polyomino limit to one model limit for `b`. -/
theorem transfer_model {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (s k : ℝ)
    (hb : Tendsto (fun n => b n / model c s k n) atTop (𝓝 1))
    (hlower : ∀ n, 0 ≤ b (n + 1) - 2 * a (n + 1))
    (hupper : ∀ n, b (n + 1) - 2 * a (n + 1) ≤ 4 * (b (n + 1) - b n)) :
    Tendsto (fun n => a n / model (c / 2) s k n) atTop (𝓝 1) := by
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hbs := hb.comp hsucc
  have hprev := hb.mul (model_consecutive_ratio hc s k)
  have hmpos (n : ℕ) : 0 < model c s k (n + 1) := by
    unfold model
    have : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    positivity
  have hprev' : Tendsto (fun n => b n / model c s k (n + 1)) atTop (𝓝 1) := by
    have h := by simpa using hprev
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < model c s k n := by
      unfold model
      have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    field_simp [hpos.ne']
  have hd : Tendsto
      (fun n => 4 * ((b (n + 1) - b n) / model c s k (n + 1))) atTop (𝓝 0) := by
    simpa [sub_div] using (hbs.sub hprev').const_mul (4 : ℝ)
  have herr : Tendsto
      (fun n => (b (n + 1) - 2 * a (n + 1)) / model c s k (n + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n => div_nonneg (hlower n) (hmpos n).le) (fun n => by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hupper n) (hmpos n).le)
  have hadd : Tendsto (fun n => a (n + 1) / model (c / 2) s k (n + 1)) atTop (𝓝 1) := by
    refine (show Tendsto
        (fun n => b (n + 1) / model c s k (n + 1) -
          (b (n + 1) - 2 * a (n + 1)) / model c s k (n + 1))
        atTop (𝓝 1) by simpa using hbs.sub herr).congr ?_
    intro n
    rw [← sub_div]
    have hm : model (c / 2) s k (n + 1) = model c s k (n + 1) / 2 := by
      unfold model
      ring
    rw [hm]
    ring
  exact (tendsto_add_atTop_iff_nat 1).mp hadd

open Complex Function
open scoped Real

/-- Euler's product on the open unit disk. -/
noncomputable def eulerProduct (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

theorem tendsto_eulerProduct_zero : Tendsto eulerProduct (𝓝 (0 : ℂ)) (𝓝 1) := by
  have h := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 0) (g := 0)
    (f := fun (q : ℂ) (n : ℕ) => -q ^ (n + 1)) (bound := fun n => (1 / 2 : ℝ) ^ (n + 1))
  simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at h
  unfold eulerProduct
  simp_rw [sub_eq_add_neg]
  refine h
    (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
    (fun k => by simpa using ((continuous_pow (M := ℂ) (k + 1)).tendsto 0).neg) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _

private noncomputable def tau (z : ℂ) : ℂ := Complex.I * z / (2 * (Real.pi : ℂ))

private theorem tau_im (z : ℂ) : (tau z).im = z.re / (2 * Real.pi) := by
  unfold tau
  have h : (2 * (Real.pi : ℂ)) = ↑(2 * Real.pi) := by push_cast; rfl
  rw [h, Complex.div_ofReal_im, Complex.mul_im]
  simp

private theorem nome_tau (z : ℂ) : Periodic.qParam 1 (tau z) = Complex.exp (-z) := by
  unfold Periodic.qParam tau
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]
  ring_nf
  norm_num [Complex.I_sq]

private theorem dual_nome (z : ℂ) (hz : z ≠ 0) :
    Periodic.qParam 1 (-1 / tau z) = Complex.exp (-(4 * (Real.pi : ℂ) ^ 2) * z⁻¹) := by
  unfold Periodic.qParam tau
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi, hz, Complex.I_ne_zero]
  ring_nf
  norm_num

/-- The exact prefactor produced by eta inversion. -/
noncomputable def etaPrefactor (z : ℂ) : ℂ :=
  Complex.sqrt Complex.I / Complex.sqrt (tau z) *
    (Periodic.qParam 24 (-1 / tau z) / Periodic.qParam 24 (tau z))

theorem eulerProduct_eta_ratio {z : ℂ} (hz : 0 < z.re) :
    eulerProduct (Complex.exp (-z)) / etaPrefactor z =
      eulerProduct (Complex.exp (-(4 * (Real.pi : ℂ) ^ 2) * z⁻¹)) := by
  have ht : tau z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (tau z).im
    rw [tau_im]
    positivity
  have htn : tau z ≠ 0 := by
    intro h
    have hpos : 0 < (tau z).im := ht
    simp [h] at hpos
  have hzn : z ≠ 0 := by
    intro h
    simp [h] at hz
  have he : ModularForm.eta (-1 / tau z) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (tau z) * ModularForm.eta (tau z)) :=
    ModularForm.eta_comp_eq_csqrt_I_inv ht
  change Periodic.qParam 24 (-1 / tau z) * eulerProduct (Periodic.qParam 1 (-1 / tau z)) =
    _ * (_ * (Periodic.qParam 24 (tau z) * eulerProduct (Periodic.qParam 1 (tau z)))) at he
  rw [nome_tau, dual_nome z hzn] at he
  have hI : Complex.sqrt Complex.I ≠ 0 := by
    rw [sqrt_eq_exp Complex.I_ne_zero]
    exact Complex.exp_ne_zero _
  have hs : Complex.sqrt (tau z) ≠ 0 := by
    rw [sqrt_eq_exp htn]
    exact Complex.exp_ne_zero _
  have hq : ∀ w : ℂ, Periodic.qParam 24 w ≠ 0 := fun _ => Complex.exp_ne_zero _
  unfold etaPrefactor
  field_simp [hI, hs, hq] at he ⊢
  linear_combination -he

/-- A large real part of `1 / z` makes the product after eta inversion tend to one. -/
theorem tendsto_eulerProduct_eta_ratio {l : Filter ℂ}
    (hPos : ∀ᶠ z in l, 0 < z.re)
    (hDual : Tendsto (fun z : ℂ => (z⁻¹).re) l atTop) :
    Tendsto (fun z : ℂ => eulerProduct (Complex.exp (-z)) / etaPrefactor z) l (𝓝 1) := by
  have hc : 0 < 4 * Real.pi ^ 2 := by positivity
  have ha : Tendsto (fun z : ℂ => (4 * Real.pi ^ 2) * (z⁻¹).re) l atTop :=
    hDual.const_mul_atTop hc
  have hn := Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
  have hd : Tendsto (fun z : ℂ => Complex.exp (-(4 * (Real.pi : ℂ) ^ 2) * z⁻¹)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hn.congr ?_
    intro z
    simp only [Function.comp_apply, Complex.norm_exp]
    congr 1
    have hC : -(4 * (Real.pi : ℂ) ^ 2) = ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hC, Complex.re_ofReal_mul]
    ring
  refine (tendsto_eulerProduct_zero.comp hd).congr' ?_
  filter_upwards [hPos] with z hz
  exact (eulerProduct_eta_ratio hz).symm

/-- Real parts of inverses diverge when approaching zero inside a fixed right-hand sector. -/
theorem tendsto_re_inv_in_sector {l : Filter ℂ} (Δ : ℝ) (h0 : Tendsto id l (𝓝 (0 : ℂ)))
    (hPos : ∀ᶠ z in l, 0 < z.re)
    (hSector : ∀ᶠ z in l, |z.im| ≤ Δ * z.re) :
    Tendsto (fun z : ℂ => (z⁻¹).re) l atTop := by
  let D : ℝ := 1 + Δ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hRe : Tendsto (fun z : ℂ => z.re) l (𝓝 0) := by
    simpa using Complex.continuous_re.continuousAt.tendsto.comp h0
  have hScaled : Tendsto (fun z : ℂ => D * z.re) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hRe.const_mul D,
      hPos.mono fun z hz => mul_pos hD hz⟩
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp hScaled)
  filter_upwards [hPos, hSector] with z hz hsector
  change (D * z.re)⁻¹ ≤ (z⁻¹).re
  have hnonzero : z ≠ 0 := by rintro rfl; simp at hz
  have hNorm : 0 < Complex.normSq z := Complex.normSq_pos.mpr hnonzero
  have hSquare : z.im ^ 2 ≤ (Δ * z.re) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.im) hsector 2
  rw [Complex.inv_re, ← one_div, div_le_div_iff₀ (mul_pos hD hz) hNorm,
    one_mul, Complex.normSq_apply]
  dsimp [D]
  nlinarith

/-- Euler's product has its modular prefactor as an asymptotic equivalent in each fixed sector. -/
theorem eulerProduct_sector {l : Filter ℂ} (Δ : ℝ) (h0 : Tendsto id l (𝓝 (0 : ℂ)))
    (hPos : ∀ᶠ z in l, 0 < z.re)
    (hSector : ∀ᶠ z in l, |z.im| ≤ Δ * z.re) :
    Tendsto (fun z : ℂ => eulerProduct (Complex.exp (-z)) / etaPrefactor z) l (𝓝 1) :=
  tendsto_eulerProduct_eta_ratio hPos (tendsto_re_inv_in_sector Δ h0 hPos hSector)

private theorem sqrt_nonzero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  rw [sqrt_eq_exp hz]
  exact Complex.exp_ne_zero _

private theorem sqrt_square {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
  convert Complex.exp_log hz using 2
  push_cast
  ring

private theorem sqrt_scale (d : ℝ) (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) :
    Complex.sqrt ((d : ℂ) * z) = Complex.sqrt (d : ℂ) * Complex.sqrt z := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [sqrt_eq_exp (mul_ne_zero hd' hz), sqrt_eq_exp hd', sqrt_eq_exp hz,
    Complex.log_ofReal_mul hd hz, ← Complex.ofReal_log hd.le, ← Complex.exp_add]
  congr 1
  ring

private theorem sqrt_eta_scale {z : ℂ} (hz : 0 < z.re) :
    Complex.sqrt Complex.I / Complex.sqrt (tau z) =
      Complex.sqrt (2 * (Real.pi : ℂ)) / Complex.sqrt z := by
  have hzn : z ≠ 0 := by rintro rfl; simp at hz
  have ht : tau z ≠ 0 := by
    unfold tau
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hzn) (by exact_mod_cast Real.two_pi_pos.ne')
  have hC : 0 < 2 * Real.pi := Real.two_pi_pos
  have hC' : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have ha : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have harg : Complex.arg Complex.I + Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    have hs := abs_lt.mp ha
    constructor <;> linarith [Real.pi_pos]
  have hlog : Complex.log (tau z) = Complex.log Complex.I + Complex.log z -
      Complex.log ((2 * Real.pi : ℝ) : ℂ) := by
    have hscale : tau z = Complex.I * z * ((((2 * Real.pi : ℝ)⁻¹) : ℝ) : ℂ) := by
      unfold tau
      push_cast
      ring
    rw [hscale, Complex.log_mul_ofReal _ (inv_pos.mpr hC) _
      (mul_ne_zero Complex.I_ne_zero hzn), Real.log_inv,
      Complex.ofReal_neg, Complex.ofReal_log hC.le, Complex.log_mul Complex.I_ne_zero hzn harg]
    ring
  push_cast at hC' hlog
  rw [sqrt_eq_exp Complex.I_ne_zero, sqrt_eq_exp ht, sqrt_eq_exp hC', sqrt_eq_exp hzn,
    hlog, ← Complex.exp_sub, ← Complex.exp_sub]
  congr 1
  ring

private theorem nome_tau_24 (z : ℂ) :
    Periodic.qParam 24 (tau z) = Complex.exp (-z / 24) := by
  unfold Periodic.qParam tau
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]
  ring_nf
  norm_num [Complex.I_sq]

private theorem dual_nome_24 (z : ℂ) (hz : z ≠ 0) :
    Periodic.qParam 24 (-1 / tau z) = Complex.exp (-(Real.pi : ℂ) ^ 2 / (6 * z)) := by
  unfold Periodic.qParam tau
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi, hz, Complex.I_ne_zero]
  ring_nf
  norm_num

/-- The leading Euler-product expression, with the principal complex square root. -/
noncomputable def eulerLeading (z : ℂ) : ℂ :=
  Complex.sqrt (2 * (Real.pi : ℂ)) / Complex.sqrt z *
    Complex.exp (-(Real.pi : ℂ) ^ 2 / (6 * z))

theorem etaPrefactor_eq_leading {z : ℂ} (hz : 0 < z.re) :
    etaPrefactor z = eulerLeading z * Complex.exp (z / 24) := by
  have hzn : z ≠ 0 := by rintro rfl; simp at hz
  unfold etaPrefactor eulerLeading
  rw [sqrt_eta_scale hz, nome_tau_24, dual_nome_24 z hzn, ← Complex.exp_sub,
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem eulerProduct_sector_leading {l : Filter ℂ} (Δ : ℝ)
    (h0 : Tendsto id l (𝓝 (0 : ℂ)))
    (hPos : ∀ᶠ z in l, 0 < z.re)
    (hSector : ∀ᶠ z in l, |z.im| ≤ Δ * z.re) :
    Tendsto (fun z : ℂ => eulerProduct (Complex.exp (-z)) / eulerLeading z) l (𝓝 1) := by
  have hc : Tendsto (fun z : ℂ => Complex.exp (z / 24)) l (𝓝 1) := by
    have hcont : Continuous (fun z : ℂ => Complex.exp (z / 24)) :=
      Complex.continuous_exp.comp (continuous_id.div_const _)
    simpa using hcont.continuousAt.tendsto.comp h0
  have h := (eulerProduct_sector Δ h0 hPos hSector).mul hc
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hPos] with z hz
  rw [etaPrefactor_eq_leading hz, div_mul_eq_div_div, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

private theorem eulerProduct_scaled_sector {l : Filter ℂ} {d : ℝ} (hd : 0 < d) (Δ : ℝ)
    (h0 : Tendsto id l (𝓝 (0 : ℂ)))
    (hPos : ∀ᶠ z in l, 0 < z.re)
    (hSector : ∀ᶠ z in l, |z.im| ≤ Δ * z.re) :
    Tendsto (fun z : ℂ => eulerProduct (Complex.exp (-((d : ℂ) * z))) /
      eulerLeading ((d : ℂ) * z)) l (𝓝 1) := by
  let f (z : ℂ) := (d : ℂ) * z
  have hf : Tendsto f l (𝓝 0) := by
    have hcont : Continuous f := continuous_const.mul continuous_id
    simpa [f, Function.comp_def] using hcont.continuousAt.tendsto.comp h0
  have h0' : Tendsto id (map f l) (𝓝 0) := by simpa [Tendsto] using hf
  have hPos' : ∀ᶠ z in map f l, 0 < z.re := by
    rw [Filter.eventually_map]
    filter_upwards [hPos] with z hz
    change 0 < ((d : ℂ) * z).re
    rw [Complex.re_ofReal_mul]
    exact mul_pos hd hz
  have hSector' : ∀ᶠ z in map f l, |z.im| ≤ Δ * z.re := by
    rw [Filter.eventually_map]
    filter_upwards [hSector] with z hz
    change |((d : ℂ) * z).im| ≤ Δ * ((d : ℂ) * z).re
    rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos hd,
      mul_left_comm Δ d]
    exact mul_le_mul_of_nonneg_left hz hd.le
  exact (eulerProduct_sector_leading Δ h0' hPos' hSector').comp tendsto_map

/-- The analytic eta quotient for the comparison coefficients, evaluated at `q = exp(-z)`. -/
noncomputable def bAtExp (z : ℂ) : ℂ :=
  eulerProduct (Complex.exp (-(2 * z))) ^ 2 /
    ((1 + Complex.exp (-z)) * eulerProduct (Complex.exp (-z)) ^ 4 *
      eulerProduct (Complex.exp (-(4 * z))))

/-- The leading term for the analytic comparison series. `sqrt z ^ 3` uses the principal branch. -/
noncomputable def bLeading (z : ℂ) : ℂ :=
  Complex.sqrt z ^ 3 / (2 * Complex.sqrt (2 * (Real.pi : ℂ)) ^ 3) *
    Complex.exp (13 * (Real.pi : ℂ) ^ 2 / (24 * z))

open scoped ComplexOrder in
private theorem leading_recombination {z : ℂ} (hz : z ≠ 0) :
    eulerLeading (2 * z) ^ 2 / (eulerLeading z ^ 4 * eulerLeading (4 * z)) =
      2 * bLeading z := by
  unfold eulerLeading bLeading
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hC : Complex.sqrt (2 * (Real.pi : ℂ)) ≠ 0 := sqrt_nonzero (mul_ne_zero (by norm_num) hp)
  have hs : Complex.sqrt z ≠ 0 := sqrt_nonzero hz
  have h2 : Complex.sqrt (2 * z) = Complex.sqrt (2 : ℂ) * Complex.sqrt z := by
    simpa using sqrt_scale 2 (by norm_num) hz
  have h4 : Complex.sqrt (4 * z) = 2 * Complex.sqrt z := by
    have h4' : Complex.sqrt (4 : ℂ) = 2 := by
      have h : (0 : ℂ) ≤ 4 := by exact_mod_cast (show (0 : ℝ) ≤ 4 by norm_num)
      rw [Complex.sqrt_of_nonneg h]
      norm_num
    simpa [h4'] using sqrt_scale 4 (by norm_num) hz
  rw [h2, h4, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    mul_mul_mul_comm, ← Complex.exp_add, mul_div_mul_comm, div_pow, mul_pow,
    sqrt_square (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_sub]
  have hexp : (2 : ℂ) * (-(Real.pi : ℂ) ^ 2 / (6 * (2 * z))) -
      (4 * (-(Real.pi : ℂ) ^ 2 / (6 * z)) +
        -(Real.pi : ℂ) ^ 2 / (6 * (4 * z))) = 13 * (Real.pi : ℂ) ^ 2 / (24 * z) := by
    field_simp [hz]
    ring
  simp only [Nat.cast_ofNat] at *
  rw [hexp]
  field_simp [hC, hs]

private theorem eulerLeading_ne_zero {z : ℂ} (hz : z ≠ 0) :
    eulerLeading z ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (div_ne_zero (sqrt_nonzero (mul_ne_zero (by norm_num) hp))
    (sqrt_nonzero hz)) (Complex.exp_ne_zero _)

private theorem eulerProduct_exp_ne_zero {z : ℂ} (hz : 0 < z.re) :
    eulerProduct (Complex.exp (-z)) ≠ 0 := by
  rw [← nome_tau]
  exact ModularForm.eta_tprod_ne_zero (by change 0 < (tau z).im; rw [tau_im]; positivity)

/-- The comparison series has its explicit (z^{3/2} e^{13\pi^2/(24z)})
leading term uniformly in each fixed right-half-plane sector. -/
theorem b_sector_leading {l : Filter ℂ} (Δ : ℝ)
    (h0 : Tendsto id l (𝓝 (0 : ℂ)))
    (hPos : ∀ᶠ z in l, 0 < z.re)
    (hSector : ∀ᶠ z in l, |z.im| ≤ Δ * z.re) :
    Tendsto (fun z : ℂ => bAtExp z / bLeading z) l (𝓝 1) := by
  let R (z : ℂ) := eulerProduct (Complex.exp (-z)) / eulerLeading z
  have h1 : Tendsto R l (𝓝 1) := eulerProduct_sector_leading Δ h0 hPos hSector
  have h2 : Tendsto (fun z => R (2 * z)) l (𝓝 1) := by
    simpa [R] using eulerProduct_scaled_sector (d := 2) (by norm_num) Δ h0 hPos hSector
  have h4 : Tendsto (fun z => R (4 * z)) l (𝓝 1) := by
    simpa [R] using eulerProduct_scaled_sector (d := 4) (by norm_num) Δ h0 hPos hSector
  have hf : Tendsto (fun z : ℂ => 2 / (1 + Complex.exp (-z))) l (𝓝 1) := by
    have hq : Tendsto (fun z : ℂ => Complex.exp (-z)) l (𝓝 1) := by
      simpa [Function.comp_def] using (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h0
    have h := (tendsto_const_nhds (x := (2 : ℂ))).div (hq.const_add 1) (by norm_num)
    norm_num at h
    exact h
  have hR : Tendsto (fun z => R (2 * z) ^ 2 / (R z ^ 4 * R (4 * z))) l (𝓝 1) := by
    have h := (h2.pow 2).div ((h1.pow 4).mul h4) (by norm_num)
    norm_num at h
    exact h
  refine (show Tendsto (fun z : ℂ => (2 / (1 + Complex.exp (-z))) *
      (R (2 * z) ^ 2 / (R z ^ 4 * R (4 * z)))) l (𝓝 1) by simpa using hf.mul hR).congr' ?_
  filter_upwards [hPos] with z hz
  have hzn : z ≠ 0 := by rintro rfl; simp at hz
  have hL1 := eulerLeading_ne_zero hzn
  have hL2 := eulerLeading_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hzn)
  have hL4 := eulerLeading_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hzn)
  have hE1 := eulerProduct_exp_ne_zero hz
  have hE4 : eulerProduct (Complex.exp (-(4 * z))) ≠ 0 :=
    eulerProduct_exp_ne_zero (by simp [Complex.mul_re]; positivity)
  have hb : bLeading z ≠ 0 := by
    have h := leading_recombination hzn
    intro hzero
    rw [hzero, mul_zero] at h
    exact (div_ne_zero (pow_ne_zero 2 hL2) (mul_ne_zero (pow_ne_zero 4 hL1) hL4)) h
  have hq : 1 + Complex.exp (-z) ≠ 0 := by
    intro h
    have h' : Complex.exp (-z) = -1 := by linear_combination h
    have hn := congrArg norm h'
    rw [Complex.norm_exp, Complex.neg_re, norm_neg, norm_one,
      Real.exp_eq_one_iff] at hn
    linarith
  have recombine (a b c d e f r s : ℂ)
      (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
      (hf : f ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
      (h : d ^ 2 / (e ^ 4 * f) = 2 * s) :
      2 / r * ((a / d) ^ 2 / ((b / e) ^ 4 * (c / f))) =
        a ^ 2 / (r * b ^ 4 * c) / s := by
    have ht : 2 * e ^ 4 * f / d ^ 2 = 1 / s := by
      apply (div_eq_div_iff (pow_ne_zero _ hd) hs).2
      have h' := (div_eq_iff (mul_ne_zero (pow_ne_zero _ he) hf)).mp h
      linear_combination -h'
    calc
      _ = a ^ 2 / (r * b ^ 4 * c) * (2 * e ^ 4 * f / d ^ 2) := by
        field_simp [hb, hc, hd, he, hf, hr]
      _ = _ := by rw [ht]; ring
  exact recombine _ _ _ _ _ _ _ _ hE1 hE4 hL2 hL1 hL4 hq hb (leading_recombination hzn)

end LConvexAnalytic

end

section

open Filter Topology
open LConvexEquation (R)
open OMA.S_oeis_a126764 LConvexCount LConvexDiagonal LConvexBounds
open LConvexAnalytic (model)
namespace LConvexTransfer

noncomputable def positiveCoeff (n : ℕ) : ℤ :=
  PowerSeries.coeff n (∏ j ∈ Finset.range n,
    (1 + (PowerSeries.X:R)^(2*j+3))*areaGeom (j+1)^3)

private theorem prefix_P {i n : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (diag 0 (pack P)) =
      PowerSeries.coeff i (∏ j ∈ Finset.range n, partFactor j) := by
  rw [diag_P_prod n, PowerSeries.coeff_mul]
  calc
   _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
       PowerSeries.coeff p.1 (∏ j ∈ Finset.range n, partFactor j) *
       PowerSeries.coeff p.2 (1:R) := by
       apply Finset.sum_congr rfl
       intro p hp
       have h : p.1+p.2=i := by simpa using hp
       rw [diag_P_stable (show p.2 ≤ n by omega)]
   _ = _ := by rw [← PowerSeries.coeff_mul, mul_one]

theorem B_coeff (n : ℕ) : PowerSeries.coeff n B = positiveCoeff n := by
  have he : areaDenomInv n * (∏ j ∈ Finset.range n, partFactor j) =
      ∏ j ∈ Finset.range n, ((1+(PowerSeries.X:R)^(2*j+3))*areaGeom (j+1)^3) := by
    unfold areaDenomInv partFactor
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    ring
  unfold B positiveCoeff
  rw [← he, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.1+p.2=n := by simpa using hp
  rw [D_stable (show p.1 ≤ n by omega), prefix_P (show p.2 ≤ n by omega)]

/-- Two independent inputs remain: the geometric enumeration and the coefficient asymptotic. -/
theorem area_asymptotic
    (count : ∀ n, (a n : ℤ) = areaSeriesCoeff n)
    (coeffLimit : Tendsto (fun n : ℕ => (positiveCoeff n : ℝ) /
      model (13*Real.sqrt 2/384) (-(3:ℝ)/2) (Real.pi*Real.sqrt (13/6)) n)
      atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (13 * Real.sqrt 2 / 768) * Real.exp (Real.pi * Real.sqrt (13 * (n : ℝ) / 6))
        / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hb (n : ℕ) : 0 ≤ (positiveCoeff (n+1) : ℝ) - 2*(a (n+1):ℝ) ∧
      (positiveCoeff (n+1):ℝ) - 2*(a (n+1):ℝ) ≤
      4*((positiveCoeff (n+1):ℝ) - positiveCoeff n) := by
    have he := discrepancy n
    rw [B_coeff, B_coeff, ← count] at he
    exact_mod_cast he
  have h := LConvexAnalytic.transfer_model (a:=fun n => (a n:ℝ)) (b:=fun n => (positiveCoeff n:ℝ))
    (by positivity : 0 < 13*Real.sqrt 2/384) _ _ coeffLimit (fun n => (hb n).1) (fun n => (hb n).2)
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply h.congr
  intro n
  simp only [Pi.div_apply, model]
  congr 1
  rw [show -(3:ℝ)/2= -((3:ℝ)/2) by ring, Real.rpow_neg (by positivity)]
  rw [mul_assoc Real.pi, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 13/6)]
  rw [show (13:ℝ)/6*n=13*n/6 by ring]
  ring

end LConvexTransfer

end

section

open LConvexEquation (R)
open LConvexCount LConvexDiagonal LConvexCoefficients OMA.S_oeis_a126764
open scoped BigOperators
namespace LConvexWidth

noncomputable def geomT : R2 := PowerSeries.mk fun _ => 1

private theorem geomT_inverse : (1-(PowerSeries.X:R2))*geomT = 1 := by
  ext k : 1
  rcases k with _ | k
  · simp [sub_mul, geomT]
  · simp [sub_mul, geomT, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

private theorem diag_geomT (j : ℕ) : diag j geomT = areaGeom (j+1) := by
  have ha := one_sub_X_pow_mul_areaGeom (j:=j+1) (by omega)
  have hb := congrArg (diag j) geomT_inverse
  simp only [map_mul, map_sub, map_one, diag_X] at hb
  calc diag j geomT = diag j geomT * ((1-PowerSeries.X^(j+1))*areaGeom (j+1)) := by rw [ha, mul_one]
       _ = ((1-PowerSeries.X^(j+1))*diag j geomT)*areaGeom (j+1) := by ring
       _ = _ := by rw [hb, one_mul]

private theorem coeff_geomTsq (j : ℕ) : PowerSeries.coeff j (geomT^2) = ((j+1:ℕ):R) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ j]
  simp [geomT]

/-- Removing the constant row in t makes the finite diagonal sum start at r+1. -/
private theorem diag_positive_width (j n : ℕ) (u : ℕ → ℤ) (g : R2)
    (h0 : PowerSeries.coeff 0 g = 0)
    (hg : ∀ r, PowerSeries.coeff (r+1) g = PowerSeries.C (u r))
    (f : ℕ → ℤ) :
    PowerSeries.coeff n (diag j g * PowerSeries.mk f) =
      ∑ r ∈ Finset.range n, u r * shift f ((j+1)*(r+1)) n := by
  let v (r : ℕ) : R := PowerSeries.coeff r g * PowerSeries.mk f
  have he : PowerSeries.mk v = g * PowerSeries.C (PowerSeries.mk f) := by
    ext r : 1
    simp [v, PowerSeries.coeff_mul_C]
  rw [← diag_C j (PowerSeries.mk f), ← map_mul, ← he, ← pack_table, diag_coeff, Finset.sum_range_succ']
  have hv0 : shift (table v 0) ((j+1)*0) n = 0 := by simp [table, v, h0, shift]
  rw [hv0, add_zero]
  apply Finset.sum_congr rfl
  intro r hr
  unfold shift table v
  split
  · rw [hg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  · simp

theorem width_weight_coeff (j n : ℕ) (f : ℕ → ℤ) :
    PowerSeries.coeff n ((areaGeom (j+1)^2-1)*PowerSeries.mk f) =
      ∑ r ∈ Finset.range n, ((r+2:ℕ):ℤ) * shift f ((j+1)*(r+1)) n := by
  rw [← diag_geomT, ← map_pow, ← map_one (diag j), ← map_sub]
  apply diag_positive_width
  · rw [map_sub, coeff_geomTsq]; simp
  · intro r
    simp [coeff_geomTsq, PowerSeries.coeff_one]
    ring

theorem outer_width_coeff (j n : ℕ) (f : ℕ → ℤ) :
    PowerSeries.coeff n ((areaGeom (j+1)-1)*PowerSeries.mk f) =
      ∑ r ∈ Finset.range n, shift f ((j+1)*(r+1)) n := by
  rw [← diag_geomT, ← map_one (diag j), ← map_sub]
  simpa only [one_mul] using diag_positive_width j n (fun _ => 1) (geomT-1)
    (by simp [geomT]) (by intro r; simp [geomT, PowerSeries.coeff_one]) f

def Peel (C : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ k r e,
  C k r e = (if e=0 then 1 else 0) +
    ∑ j ∈ Finset.range k, ((k-j+1:ℕ):ℤ) *
      ∑ m ∈ Finset.range e, ((m+2:ℕ):ℤ) * shift (C j m) ((j+1)*(m+1)) e

def Total (C : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ n,
  (a n:ℤ) = (if n=0 then 1 else 0) +
    ∑ k ∈ Finset.range n, ∑ r ∈ Finset.range n, shift (C k r) ((k+1)*(r+1)) n

theorem excess_independent {C} (hp : Peel C) (k r : ℕ) : C k r = C k 0 := by
  funext e
  exact (hp k r e).trans (hp k 0 e).symm

theorem count_eq_width (C : ℕ → ℕ → ℕ → ℤ) (hp : Peel C) (k : ℕ) :
    PowerSeries.mk (C k 0) = areaWidthSeries k := by
  apply eq_areaWidthSeries_of_widthPrefix (fun k => PowerSeries.mk (C k 0))
  intro l
  ext n
  rw [widthPrefix, map_add, map_sum, PowerSeries.coeff_one, PowerSeries.coeff_mk, hp l 0 n]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hcast : ((l:R)-j+1) = PowerSeries.C (((l-j+1:ℕ):ℤ)) := by
    simp [Nat.cast_sub (show j≤l by omega)]
  rw [hcast, PowerSeries.coeff_C_mul, width_weight_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [excess_independent hp j m]

theorem geometric_count (C : ℕ → ℕ → ℕ → ℤ) (hp : Peel C) (ht : Total C) (n : ℕ) :
    (a n:ℤ) = areaSeriesCoeff n := by
  rw [ht n, areaSeriesCoeff]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hn := Finset.mem_range.mp hk
  have h : (∑ r ∈ Finset.range n, shift (C k r) ((k+1)*(r+1)) n) =
      PowerSeries.coeff n ((areaGeom (k+1)-1)*PowerSeries.mk (C k 0)) := by
    rw [outer_width_coeff]
    apply Finset.sum_congr rfl
    intro r _
    rw [excess_independent hp k r]
  rw [h, count_eq_width C hp]
  have hg := one_sub_X_pow_mul_areaGeom (j:=k+1) (by omega)
  have heq : (areaGeom (k+1) - 1)*areaWidthSeries k =
      PowerSeries.X^(k+1) * (areaWidthSeries k * areaGeom (k+1)) := by
    linear_combination areaWidthSeries k * hg
  rw [heq, PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
  rfl

end LConvexWidth

end

section

open OMA.S_oeis_a126764 LConvexCoefficients

namespace LConvexWidth

private abbrev AreaProfile (n : ℕ) := {d : AreaRowData // areaRowDataArea d = n}

private theorem areaProfile_finite (n : ℕ) : Finite (AreaProfile n) :=
  Finite.of_injective
    (fun d => (⟨areaRowDataShape d.1, mem_areaShapes.mpr
      ⟨(areaRowDataShape_card _).trans d.2,
        areaRowDataShape_isNormalized _, areaRowDataShape_isLConvex _⟩⟩ : areaShapes n))
    (fun _a _b hab => Subtype.ext (areaRowDataEquiv.symm.injective
      (Subtype.ext (congrArg (fun x : areaShapes n => x.1) hab))))

private theorem width_area_le (d : AreaRowData) (w : ℕ) :
    w * (rowWidthCut d w).card ≤ areaRowDataArea d := by
  calc
    _ = ∑ _y ∈ rowWidthCut d w, w := by simp [mul_comm]
    _ ≤ ∑ y ∈ rowWidthCut d w, (d.rows y).card := by
      exact Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

instance widthProfile_finite (w r n : ℕ) : Finite (WidthProfile w r n) := by
  let _ : Finite (AreaProfile n) := areaProfile_finite n
  exact Finite.of_injective (fun d => (⟨d.1, d.2.2.2.2⟩ : AreaProfile n))
    (fun _ _ h => Subtype.ext (congrArg (fun x : AreaProfile n => x.1) h))

theorem widthProfile_area_lower {w r n : ℕ} (p : WidthProfile w r n) : w*r ≤ n := by
  simpa only [p.2.2.2.1, p.2.2.2.2] using width_area_le p.1 w

private theorem realized_nonempty {n : ℕ} (hn : 0 < n) (d : AreaProfile n) :
    (realizedRowWidths d.1).Nonempty := by
  unfold realizedRowWidths
  rw [Finset.image_nonempty]
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hz := d.2
  simp only [areaRowDataArea, he, Finset.sum_empty] at hz
  omega

private noncomputable def splitProfile {n : ℕ} (hn : 0 < n) (d : AreaProfile n) :
    Σ k : Fin n, Σ r : Fin n, WidthProfile (k.val+1) (r.val+1) n := by
  let s := realizedRowWidths d.1
  let w := s.max' (realized_nonempty hn d)
  let t := (rowWidthCut d.1 w).card
  have hw : w ∈ s := Finset.max'_mem _ _
  have hwp := realizedRowWidths_pos d.1 hw
  have htp : 0 < t := Finset.card_pos.mpr (rowWidthCut_greatest_pos_of_realized d.1 hw)
  have hwt : w * t ≤ n := (width_area_le d.1 w).trans_eq d.2
  have hwl : w ≤ n := (Nat.le_mul_of_pos_right w htp).trans hwt
  have htl : t ≤ n := (Nat.le_mul_of_pos_left t hwp).trans hwt
  have hw' : w-1+1 = w := by omega
  have ht' : t-1+1 = t := by omega
  refine ⟨⟨w-1, by omega⟩, ⟨t-1, by omega⟩, d.1, ?_⟩
  change w-1+1 ∈ s ∧ (∀ k ∈ s, k ≤ w-1+1) ∧
    (rowWidthCut d.1 (w-1+1)).card = t-1+1 ∧ areaRowDataArea d.1 = n
  rw [hw', ht']
  exact ⟨hw, fun k hk => Finset.le_max' _ _ hk, rfl, d.2⟩

private def forgetProfile {n : ℕ}
    (s : Σ k : Fin n, Σ r : Fin n, WidthProfile (k.val+1) (r.val+1) n) :
    AreaProfile n := ⟨s.2.2.1, s.2.2.2.2.2.2⟩

private theorem forget_split {n : ℕ} (hn : 0 < n) (d : AreaProfile n) :
    forgetProfile (splitProfile hn d) = d := rfl

private theorem forget_injective {n : ℕ} : Function.Injective (@forgetProfile n) := by
  rintro ⟨k, r, d⟩ ⟨l, s, e⟩ h
  have he : d.1 = e.1 := congrArg Subtype.val h
  have hkl : k = l := by
    apply Fin.ext
    have h₁ := d.2.2.1 (l.val+1) (he ▸ e.2.1)
    have h₂ := e.2.2.1 (k.val+1) (he ▸ d.2.1)
    omega
  subst l
  have hrs : r = s := by
    apply Fin.ext
    have h₁ := d.2.2.2.1
    have h₂ := e.2.2.2.1
    rw [he, h₂] at h₁
    omega
  subst s
  have hd : d = e := Subtype.ext he
  subst e
  rfl

private noncomputable def profileEquiv {n : ℕ} (hn : 0 < n) :
    AreaProfile n ≃ Σ k : Fin n, Σ r : Fin n, WidthProfile (k.val+1) (r.val+1) n :=
  { toFun := splitProfile hn
    invFun := forgetProfile
    left_inv := forget_split hn
    right_inv := fun s => forget_injective (forget_split hn (forgetProfile s)) }

private theorem widthCount_shift (n k r : ℕ) :
    shift (widthCount k r) ((k+1)*(r+1)) n =
      (Nat.card (WidthProfile (k+1) (r+1) n) : ℤ) := by
  by_cases h : (k+1)*(r+1) ≤ n
  · simp [shift, h, widthCount, Nat.add_sub_of_le h]
  · have : IsEmpty (WidthProfile (k+1) (r+1) n) := ⟨fun d => h <| by
      simpa only [d.2.2.2.1, d.2.2.2.2] using width_area_le d.1 (k+1)⟩
    simp [shift, h]

/-- Partition the nonempty profiles by maximum width and its multiplicity. -/
theorem widthCount_total : Total widthCount := by
  classical
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  simp only [if_neg hn, zero_add, widthCount_shift]
  rw [a_eq_card_rowData, Nat.card_congr (profileEquiv (Nat.pos_of_ne_zero hn))]
  let (k r : Fin n) : Fintype (WidthProfile (k.val+1) (r.val+1) n) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.card_sigma]
  push_cast
  simp_rw [← Nat.card_eq_fintype_card]
  exact Fin.sum_univ_eq_sum_range (fun r => (Nat.card (WidthProfile (k.val+1) (r+1) n) : ℤ)) n


end LConvexWidth

end

section

open OMA.S_oeis_a126764 AreaRowData

namespace OMA.S_oeis_a126764.AreaRowData

theorem removeWide_recover_rows {d : AreaRowData} {j w r : ℕ} {off split anchor : ℤ}
    {hr hs hsub hex hj}
    (hw : ∀ y, WideBand split r y → d.rows y = layerInterval 0 w) (y : ℤ) :
    insertedWideRows (removeWide d j r off split hr hs hsub hex hj) w r off split anchor y =
      d.rows y := by
  unfold insertedWideRows
  split_ifs with hy
  · exact (hw y hy).symm
  · change moveRow (moveRow (d.rows (frontRow split r (backRow split r anchor y))) (-off)) off = _
    rw [front_back hy, moveRow_moveRow, neg_add_cancel, moveRow_zero]

end OMA.S_oeis_a126764.AreaRowData

namespace OMA.S_oeis_a126764.WideRemoval

open AreaRowData

structure Removed {w r n : ℕ} (p : WidthProfile w r n) where
  split : ℤ
  off : ℤ
  j : ℕ
  hr : r ≤ p.1.height
  hs : 0 ≤ split ∧ split ≤ ((p.1.height-r : ℕ) : ℤ)
  hj : 0 < j
  hjw : j < w
  ho : 0 ≤ off ∧ off + (j : ℤ) ≤ w
  band : ∀ y : ℤ, WideBand split r y ↔ y ∈ rowWidthCut p.1 w
  sub : ∀ y, ¬WideBand split r y → p.1.rows y ⊆ layerInterval off j
  exists_max : ∃ y, ¬WideBand split r y ∧ p.1.rows y = layerInterval off j

noncomputable def Removed.core {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) : AreaRowData :=
  removeWide p.1 a.j r a.off a.split a.hr a.hs a.sub a.exists_max a.hj

theorem Removed.core_width {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) :
    a.j ∈ realizedRowWidths a.core := removeWide_width

theorem Removed.core_max {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) :
    ∀ k ∈ realizedRowWidths a.core, k ≤ a.j := removeWide_max

private theorem row_eq_interval_of_nonempty {d : AreaRowData} {y : ℤ} (h : (d.rows y).Nonempty) :
    d.rows y = layerInterval ((d.rows y).min' h) (d.rows y).card := by
  have hh : (rowSupport (areaRowDataShape d) y).Nonempty := by
    simpa only [rowSupport_areaRowDataShape] using h
  simpa only [rowSupport_areaRowDataShape, layerInterval] using
    rowSupport_eq_Ico (areaRowDataShape_isLConvex d) hh

theorem Removed.wide_eq {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) {y : ℤ}
    (hy : WideBand a.split r y) : p.1.rows y = layerInterval 0 w := by
  apply Finset.eq_of_subset_of_card_le (row_subset_width p.2.1 p.2.2.1 y)
  rw [layerInterval_card]
  exact (Finset.mem_filter.mp ((a.band y).mp hy)).2

theorem Removed.recover_rows {w r n : ℕ} {p : WidthProfile w r n}
    (a : Removed p) (anchor y : ℤ) :
    insertedWideRows a.core w r a.off a.split anchor y = p.1.rows y :=
  removeWide_recover_rows (fun _ => a.wide_eq) y

private theorem cut_height {d : AreaRowData} {w : ℕ}
    (_h : (rowWidthCut d w).Nonempty) :
    (rowWidthCut d w).card ≤ d.height := by
  have hle := Finset.card_le_card (Finset.filter_subset (fun y => w ≤ (d.rows y).card)
    (Finset.Ico 0 (d.height : ℤ)))
  simpa only [rowWidthCut, Int.card_Ico, sub_zero, Int.toNat_natCast] using hle

private theorem max_cut_band {d : AreaRowData} {w r : ℕ}
    (h : (rowWidthCut d w).Nonempty) (hr : (rowWidthCut d w).card = r) :
    ∀ y, WideBand (cutStart d w h) r y ↔ y ∈ rowWidthCut d w := by
  intro y
  rw [rowWidthCut_eq_Ico d h]
  simp [WideBand, cutStart, hr]

private theorem exists_retained {w r n : ℕ} (p : WidthProfile w r n) (he : w*r < n) :
    ((Finset.Ico 0 (p.1.height : ℤ)) \ rowWidthCut p.1 w).Nonempty := by
  classical
  let s := Finset.Ico 0 (p.1.height : ℤ)
  let c := rowWidthCut p.1 w
  change (s \ c).Nonempty
  by_contra h
  have hsub : c ⊆ s := Finset.filter_subset _ _
  have hsc : s = c := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.not_nonempty_iff_eq_empty.mp h)) hsub
  have hcard (y : ℤ) (hy : y ∈ c) : (p.1.rows y).card = w :=
    le_antisymm (width_le_of_realized_le p.2.2.1 y) (Finset.mem_filter.mp hy).2
  have hh := p.2.2.2.2
  change (∑ y ∈ s, (p.1.rows y).card) = n at hh
  rw [hsc, Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul,
    show c.card = r from p.2.2.2.1, mul_comm] at hh
  exact (Nat.ne_of_lt he) (by simpa using hh)

/-- Recover the removed plateau's start and the left endpoint of the widest retained row. -/
noncomputable def extraction {w r n : ℕ} (p : WidthProfile w r n)
    (he : w*r < n) : Removed p := by
  classical
  let d := p.1
  let c := rowWidthCut d w
  have hc := rowWidthCut_greatest_pos_of_realized d p.2.1
  have hcr : c.card = r := p.2.2.2.1
  let split := cutStart d w hc
  have hband := max_cut_band hc hcr
  have hheight : r ≤ d.height := hcr ▸ cut_height hc
  have hsplit0 : 0 ≤ split := cutStart_nonnegative d w hc
  have hsplit1 : split ≤ ((d.height-r : ℕ) : ℤ) := by
    have hlast : split + (r : ℤ) - 1 ∈ c := by
      apply (hband _).mp
      have hr : 0 < r := hcr ▸ Finset.card_pos.mpr hc
      unfold WideBand
      omega
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hlast).1).2
    omega
  let s := (Finset.Ico 0 (d.height : ℤ)) \ c
  let widths := s.image fun y => (d.rows y).card
  let j := widths.max' ((Finset.image_nonempty).mpr (exists_retained p he))
  have hjmem : j ∈ widths := Finset.max'_mem _ _
  let yz := Classical.choose (Finset.mem_image.mp hjmem)
  have hyz := Classical.choose_spec (Finset.mem_image.mp hjmem)
  have hy : yz ∈ s ∧ (d.rows yz).card = j := hyz
  have hys := Finset.mem_sdiff.mp hy.1
  have hne : (d.rows yz).Nonempty := (d.nonempty_iff yz).mpr hys.1
  let off := (d.rows yz).min' hne
  have hrow : d.rows yz = layerInterval off j := by
    rw [← hy.2]
    exact row_eq_interval_of_nonempty hne
  have hj : 0 < j := hy.2 ▸ Finset.card_pos.mpr hne
  have hjw : j < w := by
    have hle := width_le_of_realized_le p.2.2.1 yz
    by_contra hh
    apply hys.2
    exact Finset.mem_filter.mpr ⟨hys.1, by omega⟩
  have hoff : 0 ≤ off ∧ off + (j : ℤ) ≤ w := by
    have hsub := row_subset_width p.2.1 p.2.2.1 yz
    have hfirst : off ∈ d.rows yz := Finset.min'_mem _ _
    have hlast : off + (j : ℤ) - 1 ∈ d.rows yz := by
      rw [hrow]
      apply Finset.mem_Ico.mpr
      constructor <;> omega
    exact ⟨d.nonnegative _ _ hfirst, by
      have hlast' := (Finset.mem_Ico.mp (hsub hlast)).2
      omega⟩
  refine ⟨split, off, j, hheight, ⟨hsplit0, hsplit1⟩, hj, hjw, hoff, hband, ?_, ?_⟩
  · intro y hy'
    rw [← hrow]
    have hnest := d.nested y yz
    apply hnest.elim (fun h => h) ?_
    intro h
    apply le_of_eq
    symm
    apply Finset.eq_of_subset_of_card_le h
    rw [hy.2]
    by_cases hyrow : y ∈ Finset.Ico 0 (d.height : ℤ)
    · apply Finset.le_max' widths
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hyrow,
        fun h => hy' ((hband y).mpr h)⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp (fun hh => hyrow ((d.nonempty_iff y).mp hh))]
      simp
  · exact ⟨yz, fun hy' => hys.2 ((hband _).mp hy'), hrow⟩


theorem Removed.core_area {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) :
    areaRowDataArea a.core = n - w*r := by
  have hw (y : ℤ) (hy : WideBand a.split r y) : (p.1.rows y).card = w := by
    rw [a.wide_eq hy, layerInterval_card]
  have hh := removeWide_area (hr := a.hr) (hs := a.hs) (hsub := a.sub)
    (hex := a.exists_max) (hj := a.hj) hw
  have ha : areaRowDataArea p.1 = n := p.2.2.2.2
  rw [ha] at hh
  change n = areaRowDataArea a.core + r*w at hh
  rw [Nat.mul_comm r w] at hh
  omega

theorem Removed.anchor_exists {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p)
    (hr : 0 < r) :
    ∃ anchor ∈ rowWidthCut a.core a.j, anchor = a.split ∨ anchor + 1 = a.split := by
  obtain ⟨y, hy, hrow⟩ := a.exists_max
  have hjy : (p.1.rows y).card = a.j := by rw [hrow, layerInterval_card]
  have near {z : ℤ} (h : a.j ≤ (p.1.rows (frontRow a.split r z)).card) :
      z ∈ rowWidthCut a.core a.j := by
    have hh : a.j ≤ (a.core.rows z).card := by
      change _ ≤ (moveRow (p.1.rows (frontRow a.split r z)) (-a.off)).card
      simpa only [card_moveRow] using h
    exact Finset.mem_filter.mpr ⟨(a.core.nonempty_iff z).mp (Finset.card_pos.mp
      (a.hj.trans_le hh)), hh⟩
  by_cases h : y < a.split
  · refine ⟨a.split-1, near ?_, Or.inr (by omega)⟩
    rw [frontRow, if_pos (by omega)]
    have hs := a.wide_eq (y := a.split) (show WideBand a.split r a.split by
      unfold WideBand
      omega)
    apply p.1.superlevels a.j y a.split _ (le_of_eq hjy.symm)
    · rw [hs, layerInterval_card]
      exact a.hjw.le
    · rw [Set.uIcc_of_le h.le]
      exact ⟨by omega, by omega⟩
  · refine ⟨a.split, near ?_, Or.inl rfl⟩
    rw [frontRow, if_neg (by omega)]
    have hy' : a.split + r ≤ y := by
      unfold WideBand at hy
      omega
    have hs := a.wide_eq (y := a.split + (r : ℤ) - 1)
      (show WideBand a.split r (a.split + (r : ℤ) - 1) by
        unfold WideBand
        omega)
    apply p.1.superlevels a.j (a.split + (r : ℤ) - 1) y _
    · rw [hs, layerInterval_card]
      exact a.hjw.le
    · exact hjy.ge
    · rw [Set.uIcc_of_le (by omega)]
      exact ⟨by omega, by omega⟩

theorem Removed.split_bounds {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p)
    (hr : 0 < r) :
    let start := cutStart a.core a.j
      (rowWidthCut_greatest_pos_of_realized a.core a.core_width)
    start ≤ a.split ∧ a.split ≤ start + ((rowWidthCut a.core a.j).card : ℤ) := by
  dsimp only
  obtain ⟨z, hz, hz'⟩ := a.anchor_exists hr
  have hzz := (cut_mem_iff_shift a.core a.j
    (rowWidthCut_greatest_pos_of_realized a.core a.core_width) z).mp hz
  have hi := Finset.mem_Ico.mp hzz
  rcases hz' with h | h <;> omega


noncomputable def Removed.coreProfile {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) :
    WidthProfile a.j (rowWidthCut a.core a.j).card (n-w*r) :=
  ⟨a.core, a.core_width, a.core_max, rfl, a.core_area⟩

theorem Removed.core_cut_pos {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) :
    0 < (rowWidthCut a.core a.j).card :=
  Finset.card_pos.mpr (rowWidthCut_greatest_pos_of_realized a.core a.core_width)

theorem Removed.core_cut_le_excess {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) :
    (rowWidthCut a.core a.j).card ≤ n-w*r :=
  (Nat.le_mul_of_pos_left _ a.hj).trans (LConvexWidth.widthProfile_area_lower a.coreProfile)

theorem Removed.off_toNat_eq {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) :
    (a.off.toNat : ℤ) = a.off := Int.toNat_of_nonneg a.ho.1

theorem Removed.off_bound {k r n : ℕ} {p : WidthProfile (k+1) r n} (a : Removed p) :
    a.off.toNat < k-(a.j-1)+1 := by
  have ho := a.ho.2
  have hj := a.hj
  have hw := a.hjw
  have ha := a.off_toNat_eq
  omega

noncomputable def Removed.coreStart {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) : ℤ :=
  cutStart a.core a.j (rowWidthCut_greatest_pos_of_realized a.core a.core_width)

noncomputable def Removed.splitIndex {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p) : ℕ :=
  (a.split-a.coreStart).toNat

theorem Removed.splitIndex_le {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p)
    (hr : 0 < r) :
    a.splitIndex ≤ (rowWidthCut a.core a.j).card := by
  have h : a.coreStart ≤ a.split ∧
      a.split ≤ a.coreStart + ((rowWidthCut a.core a.j).card : ℤ) := a.split_bounds hr
  unfold Removed.splitIndex
  omega

theorem Removed.splitIndex_eq {w r n : ℕ} {p : WidthProfile w r n} (a : Removed p)
    (hr : 0 < r) : a.coreStart + (a.splitIndex : ℤ) = a.split := by
  have h : a.coreStart ≤ a.split ∧
      a.split ≤ a.coreStart + ((rowWidthCut a.core a.j).card : ℤ) := a.split_bounds hr
  unfold Removed.splitIndex
  omega


end OMA.S_oeis_a126764.WideRemoval

end

section

namespace OMA.S_oeis_a126764.AreaRowData

open scoped BigOperators

theorem profile_cut_nonempty {j m e : ℕ} (d : WidthProfile j m e) :
    (rowWidthCut d.1 j).Nonempty := rowWidthCut_greatest_pos_of_realized d.1 d.2.1

noncomputable def splitAt {j m e : ℕ} (d : WidthProfile j m e) (t : Fin (m + 1)) : ℤ :=
  cutStart d.1 j (profile_cut_nonempty d) + t.val

noncomputable def spareAnchor {j m e : ℕ} (d : WidthProfile j m e) (t : Fin (m + 1)) : ℤ :=
  if t.val < m then splitAt d t else splitAt d t - 1

theorem profile_m_pos {j m e : ℕ} (d : WidthProfile j m e) : 0 < m := by
  rw [← d.2.2.2.1]
  exact Finset.card_pos.mpr (profile_cut_nonempty d)

theorem spareAnchor_cut {j m e : ℕ} (d : WidthProfile j m e) (t : Fin (m+1)) :
    spareAnchor d t ∈ rowWidthCut d.1 j := by
  have ht := t.isLt
  have hm := profile_m_pos d
  rw [cut_mem_iff_shift _ _ (profile_cut_nonempty d), d.2.2.2.1, Finset.mem_Ico]
  unfold spareAnchor splitAt
  split_ifs <;> omega

theorem spareAnchor_eq {j m e : ℕ} (d : WidthProfile j m e) (t : Fin (m+1)) :
    spareAnchor d t = splitAt d t ∨ spareAnchor d t + 1 = splitAt d t := by
  unfold spareAnchor
  split_ifs <;> omega

theorem splitAt_bounded {j m e : ℕ} (d : WidthProfile j m e) (t : Fin (m+1)) :
    0 ≤ splitAt d t ∧ splitAt d t ≤ (d.1.height : ℤ) := by
  have ht := t.isLt
  have hstart := cutStart_nonnegative d.1 j (profile_cut_nonempty d)
  have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp (spareAnchor_cut d t)).1
  rcases spareAnchor_eq d t with h | h <;> unfold splitAt at * <;> omega

theorem widthOffset_bounded {j w : ℕ} (hw : j < w) (o : Fin (w - j + 1)) :
    0 ≤ (o.val : ℤ) ∧ (o.val : ℤ) + (j : ℤ) ≤ w := by
  have := o.isLt
  omega

/-- Insert a width-`w` plateau into a profile of smaller maximum width `j`.
The offset gives the left endpoint of the shifted core. The split index starts at the
bottom of the core's widest block and can also denote the cut just above that block. -/
noncomputable def insertProfile {j w m r e : ℕ} (d : WidthProfile j m e) (hw : j < w)
    (hr : 0 < r) (o : Fin (w-j+1)) (t : Fin (m+1)) : WidthProfile w r (w*r+e) := by
  let q := insertWide d.1 j w r o.val (splitAt d t) (spareAnchor d t)
    d.2.1 d.2.2.1 hw hr (widthOffset_bounded hw o)
    (splitAt_bounded d t) (spareAnchor_cut d t) (spareAnchor_eq d t)
  refine ⟨q, insertWide_width, insertWide_max, insertWide_heightMultiplicity, ?_⟩
  rw [show areaRowDataArea q = areaRowDataArea d.1 + r*w from insertWide_area,
    d.2.2.2.2]
  ring

theorem insertProfile_cut {j w m r e : ℕ} (d : WidthProfile j m e) (hw : j < w)
    (hr : 0 < r) (o : Fin (w-j+1)) (t : Fin (m+1)) :
    rowWidthCut (insertProfile d hw hr o t).1 w =
      Finset.Ico (splitAt d t) (splitAt d t + (r : ℤ)) := by
  exact insertWide_cut (hj := d.2.1) (hm := d.2.2.1) (hw := hw) (hr := hr)
    (ho := widthOffset_bounded hw o) (hs := splitAt_bounded d t)
    (ha := spareAnchor_cut d t) (has := spareAnchor_eq d t)

theorem insertProfile_height {j w m r e : ℕ} (d : WidthProfile j m e) (hw : j < w)
    (hr : 0 < r) (o : Fin (w-j+1)) (t : Fin (m+1)) :
    (insertProfile d hw hr o t).1.height = d.1.height + r := rfl

theorem insertProfile_rows {j w m r e : ℕ} (d : WidthProfile j m e) (hw : j < w)
    (hr : 0 < r) (o : Fin (w-j+1)) (t : Fin (m+1)) (y : ℤ) :
    (insertProfile d hw hr o t).1.rows y =
      insertedWideRows d.1 w r o.val (splitAt d t) (spareAnchor d t) y := rfl

theorem insertProfile_rows_front {j w m r e : ℕ} (d : WidthProfile j m e) (hw : j < w)
    (hr : 0 < r) (o : Fin (w-j+1)) (t : Fin (m+1)) (y : ℤ) :
    (insertProfile d hw hr o t).1.rows (frontRow (splitAt d t) r y) =
      moveRow (d.1.rows y) o.val := by
  rw [insertProfile_rows, insertedWideRows_front]

theorem profile_maximal_row {j m e : ℕ} (d : WidthProfile j m e) :
    ∃ y, d.1.rows y = layerInterval 0 j := by
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp d.2.1
  refine ⟨y, Finset.eq_of_subset_of_card_le (row_subset_width d.2.1 d.2.2.1 y) ?_⟩
  rw [layerInterval_card, hy]

/-- The first row of the inserted cut determines the physical split. -/
theorem insertProfile_split_recover {j w m r e : ℕ} (d : WidthProfile j m e) (hw : j < w)
    (hr : 0 < r) (o : Fin (w-j+1)) (t : Fin (m+1)) :
    cutStart (insertProfile d hw hr o t).1 w (profile_cut_nonempty (insertProfile d hw hr o t)) =
      splitAt d t := by
  unfold cutStart
  apply le_antisymm
  · apply Finset.min'_le
    rw [insertProfile_cut]
    exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  · have h := Finset.min'_mem _ (profile_cut_nonempty (insertProfile d hw hr o t))
    have eq := insertProfile_cut d hw hr o t
    exact (Finset.mem_Ico.mp ((Finset.ext_iff.mp eq _).mp h)).1

end OMA.S_oeis_a126764.AreaRowData

end

section

namespace OMA.S_oeis_a126764.AreaRowData

abbrev PositiveCases (k e : ℕ) :=
  Σ j : Fin k, Σ m : Fin e, WidthProfile (j.1+1) (m.1+1) e × Fin (k-j.1+1) × Fin (m.1+2)

/-- Insert the widest rows using the available horizontal offset and vertical split. -/
noncomputable def positiveInsert (k r e : ℕ) : PositiveCases k e →
    WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e)
  | ⟨j,m,d,o,t⟩ => insertProfile d (by have := j.isLt; omega) (by omega)
      ⟨o.val, by simpa using o.isLt⟩ t

private theorem positive_height {j m e : ℕ} (p : WidthProfile j m e) : 0 < p.1.height := by
  obtain ⟨y, hy, _⟩ := Finset.mem_image.mp p.2.1
  have hy' := Finset.mem_Ico.mp hy
  omega

private theorem moves_determine_offset {j j' m m' e u v : ℕ}
    {a : WidthProfile j m e} {b : WidthProfile j' m' e}
    (h : ∀ y, moveRow (a.1.rows y) u = moveRow (b.1.rows y) v) : u = v := by
  obtain ⟨x,hx⟩ := a.1.touches_zero (positive_height a)
  obtain ⟨y,hy⟩ := b.1.touches_zero (positive_height b)
  have hxy : (u:ℤ) ∈ moveRow (b.1.rows x) v := by rw [← h]; simpa using hx
  have hyx : (v:ℤ) ∈ moveRow (a.1.rows y) u := by rw [h]; simpa using hy
  have h₁ := b.1.nonnegative x _ (mem_moveRow.mp hxy)
  have h₂ := a.1.nonnegative y _ (mem_moveRow.mp hyx)
  omega

private theorem moveRow_inj {s t : Finset ℤ} (o : ℤ) (h : moveRow s o = moveRow t o) :
    s=t := by
  ext x
  have h' : x+o ∈ moveRow s o ↔ x+o ∈ moveRow t o := by rw [h]
  simpa using h'

theorem positiveInsert_injective (k r e : ℕ) : Function.Injective (positiveInsert k r e) := by
  rintro ⟨j₁,m₁,a,o₁,t₁⟩ ⟨j₂,m₂,b,o₂,t₂⟩ h
  let f₁ : Fin (k+1-(j₁.val+1)+1) := ⟨o₁.val, by simpa using o₁.isLt⟩
  let f₂ : Fin (k+1-(j₂.val+1)+1) := ⟨o₂.val, by simpa using o₂.isLt⟩
  have hj₁ : j₁.val+1 < k+1 := by have := j₁.isLt; omega
  have hj₂ : j₂.val+1 < k+1 := by have := j₂.isLt; omega
  have hr : 0 < r+1 := by omega
  change insertProfile a hj₁ hr f₁ t₁ = insertProfile b hj₂ hr f₂ t₂ at h
  have hsplit := congrArg (fun p : WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e) =>
    cutStart p.1 (k+1) (profile_cut_nonempty p)) h
  simp only [insertProfile_split_recover] at hsplit
  have hrows (y : ℤ) : moveRow (a.1.rows y) o₁.val = moveRow (b.1.rows y) o₂.val := by
    calc _ = (insertProfile a hj₁ hr f₁ t₁).1.rows (frontRow (splitAt a t₁) (r+1) y) :=
              (insertProfile_rows_front _ _ _ _ _ _).symm
         _ = (insertProfile b hj₂ hr f₂ t₂).1.rows (frontRow (splitAt b t₂) (r+1) y) := by rw [h, hsplit]
         _ = _ := insertProfile_rows_front _ _ _ _ _ _
  have ho := moves_determine_offset hrows
  have hheight : a.1.height=b.1.height := by
    have hg := congrArg (fun p : WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e) => p.1.height) h
    simp only [insertProfile_height] at hg
    omega
  have hcore : a.1 = b.1 := by
    apply AreaRowData.ext hheight
    funext y
    apply moveRow_inj (o₂.val:ℤ)
    simpa only [ho] using hrows y
  have hj : j₁=j₂ := by
    apply Fin.ext
    have h1 := a.2.2.1 (j₂.val+1) (hcore ▸ b.2.1)
    have h2 := b.2.2.1 (j₁.val+1) (hcore ▸ a.2.1)
    omega
  subst j₂
  have hm : m₁=m₂ := by
    apply Fin.ext
    have h1 := a.2.2.2.1
    rw [hcore, b.2.2.2.1] at h1
    omega
  subst m₂
  have hab : a=b := Subtype.ext hcore
  subst b
  have hoo : o₁=o₂ := Fin.ext ho
  subst o₂
  have htt : t₁=t₂ := by
    apply Fin.ext
    unfold splitAt at hsplit
    omega
  subst t₂
  rfl

end OMA.S_oeis_a126764.AreaRowData

end

section

namespace OMA.S_oeis_a126764.AreaRowData

open WideRemoval

private theorem cutStart_width_congr {d : AreaRowData} {j j' : ℕ} (h : j = j')
    (q : (rowWidthCut d j).Nonempty) (q' : (rowWidthCut d j').Nonempty) :
    cutStart d j q = cutStart d j' q' := by
  subst j'
  rfl

theorem exists_insertProfile (k r e : ℕ) (he : 0 < e)
    (p : WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e)) :
    ∃ (j : Fin k) (m : Fin e) (d : WidthProfile (j.val+1) (m.val+1) e)
      (o : Fin ((k+1)-(j.val+1)+1)) (t : Fin (m.val+2)),
      insertProfile d (by have := j.isLt; omega) (by omega) o t = p := by
  let a := extraction p (by omega)
  let M := (rowWidthCut a.core a.j).card
  have hMpos : 0 < M :=
    Finset.card_pos.mpr (rowWidthCut_greatest_pos_of_realized a.core a.core_width)
  have hcoreArea : areaRowDataArea a.core = e := by
    rw [a.core_area]
    omega
  have hlow' : M ≤ e := by
    have h := a.core_cut_le_excess
    change M ≤ ((k+1)*(r+1)+e) - (k+1)*(r+1) at h
    omega
  have hj_bound := a.hjw
  have hjpos := a.hj
  let j : Fin k := ⟨a.j - 1, by omega⟩
  let m : Fin e := ⟨M - 1, by omega⟩
  have hj : j.val+1 = a.j := by dsimp [j]; omega
  have hm : m.val+1 = M := by dsimp [m]; omega
  let d : WidthProfile (j.val+1) (m.val+1) e :=
    ⟨a.core, by simpa only [hj] using a.core_width, by simpa only [hj] using a.core_max,
      by change (rowWidthCut a.core (j.val + 1)).card = m.val + 1
         rw [hj, hm],
      hcoreArea⟩
  let start := cutStart d.1 (j.val+1) (profile_cut_nonempty d)
  have hstart : start = cutStart a.core a.j
      (rowWidthCut_greatest_pos_of_realized a.core a.core_width) := by
    unfold start
    change cutStart a.core (j.val+1) _ = _
    exact cutStart_width_congr hj _ _
  have hsplit := a.split_bounds (by omega : 0 < r + 1)
  dsimp only at hsplit
  rw [← hstart] at hsplit
  have hdelta : 0 ≤ a.split - start ∧ a.split - start ≤ (M : ℤ) := by
    change _ ∧ a.split - start ≤ ((rowWidthCut a.core a.j).card : ℤ)
    omega
  let t : Fin (m.val+2) := ⟨(a.split-start).toNat, by omega⟩
  have hts : splitAt d t = a.split := by
    change start + ((a.split-start).toNat : ℤ) = a.split
    omega
  have hoff := a.ho
  let o : Fin ((k+1)-(j.val+1)+1) := ⟨a.off.toNat, by omega⟩
  have hos : (o.val : ℤ) = a.off := by change (a.off.toNat : ℤ) = a.off; omega
  refine ⟨j, m, d, o, t, ?_⟩
  apply Subtype.ext
  apply AreaRowData.ext
  · rw [insertProfile_height]
    change p.1.height - (r+1) + (r+1) = p.1.height
    exact Nat.sub_add_cancel a.hr
  · funext y
    rw [insertProfile_rows, hos, hts]
    exact a.recover_rows (spareAnchor d t) y

theorem positiveInsert_surjective (k r e : ℕ) (he : 0 < e) :
    Function.Surjective (positiveInsert k r e) := by
  intro p
  obtain ⟨j, m, d, o, t, h⟩ := exists_insertProfile k r e he p
  refine ⟨⟨j, m, d, ⟨o.val, by simpa using o.isLt⟩, t⟩, ?_⟩
  simpa [positiveInsert] using h

end OMA.S_oeis_a126764.AreaRowData

end

section

open scoped BigOperators
namespace OMA.S_oeis_a126764

private noncomputable def rectRows (w r : ℕ) (y : ℤ) : Finset ℤ :=
  if y ∈ Finset.Ico 0 (r:ℤ) then Finset.Ico 0 (w:ℤ) else ∅

private theorem between_Ico_zero {u v x b : ℤ} (hu : u ∈ Finset.Ico 0 b)
    (hv : v ∈ Finset.Ico 0 b) (hx : x ∈ Set.uIcc u v) : x ∈ Finset.Ico 0 b :=
  Finset.mem_Ico.mpr ⟨(le_min (Finset.mem_Ico.mp hu).1 (Finset.mem_Ico.mp hv).1).trans hx.1,
    hx.2.trans_lt (max_lt (Finset.mem_Ico.mp hu).2 (Finset.mem_Ico.mp hv).2)⟩

noncomputable def rectangleData (k r : ℕ) : AreaRowData where
  height := r+1
  rows := rectRows (k+1) (r+1)
  nonempty_iff y := by
    unfold rectRows
    split
    · simp_all
    · simp_all
  intervals u v y hu hv x hx := by
    unfold rectRows at hu hv ⊢
    split_ifs at * with h
    · exact between_Ico_zero hu hv hx
    · simp at hu
  nested u v := by
    unfold rectRows
    split_ifs <;> simp
  superlevels w u v y hu hv hy := by
    by_cases hw : w=0
    · simp [hw]
    have aux (a : ℤ) (h : w ≤ (rectRows (k+1) (r+1) a).card) :
        a ∈ Finset.Ico 0 ((r+1:ℕ):ℤ) := by
      by_contra hn
      rw [rectRows, if_neg hn, Finset.card_empty] at h
      omega
    have ha := aux u hu
    have hb := aux v hv
    have hc := between_Ico_zero ha hb hy
    simpa only [rectRows, if_pos hc, if_pos ha] using hu
  nonnegative y x hx := by
    unfold rectRows at hx
    split at hx
    · exact (Finset.mem_Ico.mp hx).1
    · simp at hx
  touches_zero _ := by
    refine ⟨0, ?_⟩
    simp [rectRows]

private theorem rectangle_width (k r : ℕ) {y : ℤ}
    (h : y ∈ Finset.Ico 0 ((r+1:ℕ):ℤ)) :
    ((rectangleData k r).rows y).card = k+1 := by
  change (rectRows _ _ _).card = _
  rw [rectRows, if_pos h, Int.card_Ico]; simp

private theorem rectangle_widths (k r : ℕ) :
    realizedRowWidths (rectangleData k r) = {k+1} := by
  ext m
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_singleton.mpr (rectangle_width k r hy)
  · intro h
    have h0 : (0:ℤ) ∈ Finset.Ico 0 ((r+1:ℕ):ℤ) := by simp
    exact Finset.mem_image.mpr ⟨0,h0,(rectangle_width k r h0).trans (Finset.mem_singleton.mp h).symm⟩

noncomputable def rectangleProfile (k r : ℕ) : WidthProfile (k+1) (r+1) ((k+1)*(r+1)) := by
  refine ⟨rectangleData k r, ?_, ?_, ?_, ?_⟩
  · simp [rectangle_widths]
  · simp [rectangle_widths]
  · have h : rowWidthCut (rectangleData k r) (k+1) = Finset.Ico 0 ((r+1:ℕ):ℤ) :=
      Finset.filter_true_of_mem fun y hy => (rectangle_width k r hy).ge
    rw [h, Int.card_Ico]; simp
  · unfold areaRowDataArea
    change (∑ y ∈ Finset.Ico 0 ((r+1:ℕ):ℤ), ((rectangleData k r).rows y).card) = _
    have he := Finset.sum_congr (s₁:= Finset.Ico (0:ℤ) ((r+1:ℕ):ℤ)) rfl
      (fun y hy => rectangle_width k r hy)
    rw [he, Finset.sum_const, Int.card_Ico]
    simp [mul_comm]

/-- At zero excess area, every row belongs to the widest block. -/
theorem full_cut_of_zero_excess {w r : ℕ} (p : WidthProfile w r (w*r)) :
    rowWidthCut p.1 w = Finset.Ico 0 (p.1.height:ℤ) := by
  let d := p.val
  let s := Finset.Ico 0 (d.height:ℤ)
  let cut := rowWidthCut d w
  have hsub : cut ⊆ s := Finset.filter_subset _ _
  have hwidth {y : ℤ} (hy : y ∈ cut) : (d.rows y).card = w := by
    obtain ⟨hy', hw⟩ := Finset.mem_filter.mp hy
    exact (p.2.2.1 _ (Finset.mem_image_of_mem _ hy')).antisymm hw
  have hcut : (∑ y ∈ cut, (d.rows y).card) = w*r := by
    rw [Finset.sum_congr rfl (fun y hy => hwidth hy), Finset.sum_const, nsmul_eq_mul]
    rw [show cut.card = r from p.2.2.2.1, Nat.mul_comm]
    rfl
  have hall : (∑ y ∈ s, (d.rows y).card) = w*r := p.2.2.2.2
  have hrem := Finset.sum_sdiff hsub (f:=fun y => (d.rows y).card)
  rw [hcut, hall] at hrem
  change cut = s
  apply Finset.Subset.antisymm hsub
  intro y hy
  by_contra h
  have hpos := Finset.card_pos.mpr ((d.nonempty_iff y).mpr hy)
  have hsmall := Finset.single_le_sum (f:=fun y => (d.rows y).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hy,h⟩)
  omega

theorem unique_rectangle (k r : ℕ) (p : WidthProfile (k+1) (r+1) ((k+1)*(r+1))) :
    p = rectangleProfile k r := by
  have hcut := full_cut_of_zero_excess p
  have hheight := p.2.2.2.1
  rw [hcut, Int.card_Ico] at hheight
  have hh : p.1.height=r+1 := by omega
  have hwidth (y : ℤ) (hy : y ∈ Finset.Ico 0 (p.1.height:ℤ)) : (p.1.rows y).card = k+1 := by
    have hc : y ∈ rowWidthCut p.1 (k+1) := hcut ▸ hy
    exact (p.2.2.1 _ (Finset.mem_image_of_mem _ hy)).antisymm (Finset.mem_filter.mp hc).2
  obtain ⟨z,hz⟩ := p.1.touches_zero (by omega)
  have hzne : (p.1.rows z).Nonempty := ⟨0,hz⟩
  have hzw := hwidth z ((p.1.nonempty_iff z).mp hzne)
  have hrowI : p.1.rows z = Finset.Ico 0 ((k+1:ℕ):ℤ) := by
    have hcast : rowSupport (areaRowDataShape p.1) z = p.1.rows z := rowSupport_areaRowDataShape _ _
    have hh' := rowSupport_eq_Ico (areaRowDataShape_isLConvex p.1) (hcast.symm ▸ hzne)
    simp only [hcast] at hh'
    have hmin : (p.1.rows z).min' hzne = 0 :=
      (Finset.min'_le _ _ hz).antisymm (p.1.nonnegative z _ (Finset.min'_mem _ hzne))
    simpa [hmin, hzw] using hh'
  apply Subtype.ext
  apply AreaRowData.ext hh
  funext y
  change p.1.rows y = rectRows (k+1) (r+1) y
  unfold rectRows
  have hyiff : y ∈ Finset.Ico 0 (p.1.height:ℤ) ↔ y ∈ Finset.Ico 0 ((r+1:ℕ):ℤ) := by rw [hh]
  split
  · rename_i hy
    have hy0 := hyiff.mpr hy
    have heq : p.1.rows y = p.1.rows z := by
      rcases p.1.nested y z with ha|ha
      · exact Finset.eq_of_subset_of_card_le ha ((hzw.trans (hwidth _ hy0).symm).le)
      · exact (Finset.eq_of_subset_of_card_le ha ((hwidth _ hy0).trans hzw.symm).le).symm
    exact heq.trans hrowI
  · rename_i hy
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hy (hyiff.mp ((p.1.nonempty_iff y).mp h)))

end OMA.S_oeis_a126764

end

section

namespace OMA.S_oeis_a126764

open AreaRowData

noncomputable def rectangleAtExcess (k r e : ℕ) (he : e = 0) :
    WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e) := by
  subst e
  exact rectangleProfile k r

/-- The inverse to peeling. Build a rectangle or insert the widest plateau into the core. -/
noncomputable def joinWidthCases (k r e : ℕ) :
    (PLift (e = 0) ⊕ PositiveCases k e) →
      WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e)
  | .inl h => rectangleAtExcess k r e h.down
  | .inr p => positiveInsert k r e p

theorem joinWidthCases_injective (k r e : ℕ) :
    Function.Injective (joinWidthCases k r e) := by
  rintro (h | p) (h' | q) hEq
  · exact congrArg Sum.inl (Subsingleton.elim _ _)
  · have he := h.down
    subst e
    exact Fin.elim0 q.2.1
  · have he := h'.down
    subst e
    exact Fin.elim0 p.2.1
  · exact congrArg Sum.inr ((positiveInsert_injective k r e) hEq)

theorem joinWidthCases_surjective (k r e : ℕ) :
    Function.Surjective (joinWidthCases k r e) := by
  intro p
  by_cases he : e = 0
  · subst e
    exact ⟨Sum.inl ⟨rfl⟩, (unique_rectangle k r p).symm⟩
  · obtain ⟨q, hq⟩ := positiveInsert_surjective k r e (Nat.pos_of_ne_zero he) p
    exact ⟨Sum.inr q, hq⟩

/-- Exact decomposition by removing the full plateau of widest rows. -/
noncomputable def widthProfilePeelEquiv (k r e : ℕ) :
    WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e) ≃
      (PLift (e=0) ⊕ PositiveCases k e) :=
  (Equiv.ofBijective (joinWidthCases k r e)
    ⟨joinWidthCases_injective k r e, joinWidthCases_surjective k r e⟩).symm


end OMA.S_oeis_a126764

end

section

open OMA.S_oeis_a126764 LConvexCoefficients
namespace LConvexWidth

abbrev PeelCases (k e : ℕ) :=
  PLift (e=0) ⊕ (Σ j : Fin k, Σ m : Fin e,
    WidthProfile (j.1+1) (m.1+1) e × Fin (k-j.1+1) × Fin (m.1+2))

theorem card_as_shift (bound : ∀ {w r n : ℕ}, WidthProfile w r n → w*r ≤ n)
    (k r n : ℕ) :
    (Nat.card (WidthProfile (k+1) (r+1) n) : ℤ) =
      shift (widthCount k r) ((k+1)*(r+1)) n := by
  unfold shift
  split
  · rename_i h
    simp [widthCount, Nat.add_sub_of_le h]
  · rename_i h
    let : IsEmpty (WidthProfile (k+1) (r+1) n) := ⟨fun p => h (bound p)⟩
    simp

theorem peel_of_equiv
    (finiteProfiles : ∀ w r n, Finite (WidthProfile w r n))
    (bound : ∀ {w r n : ℕ}, WidthProfile w r n → w*r ≤ n)
    (equiv : ∀ k r e, WidthProfile (k+1) (r+1) ((k+1)*(r+1)+e) ≃ PeelCases k e) :
    Peel widthCount := by
  classical
  let (w r n : ℕ) := finiteProfiles w r n
  intro k r e
  have h := Nat.card_congr (equiv k r e)
  have h0 : Nat.card (PLift (e=0)) = (if e=0 then 1 else 0) := by
    split
    · rename_i he
      apply Nat.card_of_subsingleton ⟨he⟩
    · rename_i he
      let : IsEmpty (PLift (e=0)) := ⟨fun p => he p.down⟩
      simp
  simp only [PeelCases, Nat.card_sum, Nat.card_sigma, Nat.card_prod, Nat.card_fin, h0] at h
  conv_lhs => unfold widthCount
  rw [h]
  push_cast
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [card_as_shift bound]
  change _ = _ * (_ * shift (widthCount _ _) _ _)
  ring

end LConvexWidth

end

section

open Complex MeasureTheory Set

open scoped Interval

namespace LConvexAnalytic

private theorem integral_int_mode (k : ℤ) :
    (∫ θ in -Real.pi..Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I)) =
      if k = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [intervalIntegral.integral_const, real_smul, sub_eq_add_neg, two_mul]
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    simp only [if_neg hk]
    simp_rw [mul_right_comm (k : ℂ)]
    rw [integral_exp_mul_complex hc]
    have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
    have hsin' : Real.sin ((k : ℝ) * -Real.pi) = 0 := by
      rw [mul_neg, Real.sin_neg, hsin, neg_zero]
    have hcos : Real.cos ((k : ℝ) * -Real.pi) = Real.cos ((k : ℝ) * Real.pi) := by
      rw [mul_neg, Real.cos_neg]
    rw [show (k : ℂ) * Complex.I * Real.pi =
      (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * -Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hsin, hsin', hcos, Complex.ofReal_zero, zero_mul, add_zero, sub_self, zero_div]

/-- Extract a coefficient of an absolutely convergent power series on a circle. -/
theorem circle_coefficient {b : ℕ → ℝ} {r : ℝ}
    {B : ℂ → ℂ} (hab : Summable fun m : ℕ => ‖b m * r ^ m‖)
    (hB : ∀ θ : ℝ, HasSum (fun m : ℕ => (b m : ℂ) *
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m)
        (B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (n : ℕ) :
    b n * r ^ n =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
        (B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * θ * Complex.I)).re := by
  let F (m : ℕ) (θ : ℝ) : ℝ :=
    (((b m * r ^ m : ℝ) : ℂ) *
      Complex.exp (((m : ℤ) - n : ℤ) * (θ : ℂ) * Complex.I)).re
  have heq (θ : ℝ) : (∑' m, F m θ) =
        (B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * θ * Complex.I)).re := by
    apply HasSum.tsum_eq
    have H := ((hB θ).mul_right (Complex.exp (-(n : ℂ) * θ * Complex.I)))
    convert Complex.reCLM.hasSum H using 2 with m
    swap
    · rfl
    dsimp [F, Complex.reCLM]
    congr 1
    simp only [Int.cast_sub, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
      mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
    rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2
    ring
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hfcont (m : ℕ) : Continuous (F m) := by dsimp [F]; fun_prop
  let μ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hint (m : ℕ) : Integrable (F m) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp ((hfcont m).intervalIntegrable _ _)
  have hbound (m : ℕ) (θ : ℝ) : ‖F m θ‖ ≤ ‖b m * r ^ m‖ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    simp [norm_mul, Complex.norm_exp]
  have hsum : Summable fun m => ∫ θ, ‖F m θ‖ ∂μ := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) (hab.mul_left (2 * Real.pi))
    calc
      _ ≤ ∫ θ, ‖b m * r ^ m‖ ∂μ :=
        integral_mono (hint m).norm (integrable_const _) (hbound m)
      _ = _ := by simp [μ, smul_eq_mul, sub_eq_add_neg, two_mul,
        Real.pi_pos.le]
  have hmode (m : ℕ) :
      (∫ θ in -Real.pi..Real.pi, F m θ) =
        if m = n then (2 * Real.pi) * (b n * r ^ n) else 0 := by
    let G : ℝ → ℂ := fun θ => Complex.exp (((m : ℤ) - n : ℤ) * (θ : ℂ) * Complex.I)
    have hg : Continuous G := by dsimp [G]; fun_prop
    change (∫ θ in -Real.pi..Real.pi, (((b m * r ^ m : ℝ) : ℂ) * G θ).re) = _
    have hre : (∫ θ in -Real.pi..Real.pi, (((b m * r ^ m : ℝ) : ℂ) * G θ).re) =
        (∫ θ in -Real.pi..Real.pi, ((b m * r ^ m : ℝ) : ℂ) * G θ).re := by
      simp_rw [intervalIntegral.integral_of_le hle]
      exact (integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
        (((continuous_const : Continuous (fun _ : ℝ => ((b m * r ^ m : ℝ) : ℂ))).mul hg).intervalIntegrable (μ := volume) _ _)))
    rw [hre, intervalIntegral.integral_const_mul]
    change (_ * (∫ θ in -Real.pi..Real.pi, Complex.exp
      ((((m : ℤ) - n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).re = _
    rw [integral_int_mode]
    by_cases h : m = n
    · subst m
      simp only [sub_self, if_pos, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      simp
      ring
    · have h' : (m : ℤ) - n ≠ 0 := by omega
      simp [h, h']
  have hfinal :
      (∫ θ in -Real.pi..Real.pi, (B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * θ * Complex.I)).re) =
        (2 * Real.pi) * (b n * r ^ n) := by
    simp_rw [← heq, intervalIntegral.integral_of_le hle]
    change (∫ θ, (∑' m, F m θ) ∂μ) = _
    rw [← integral_tsum_of_summable_integral_norm hint hsum]
    change (∑' m, ∫ θ in Ioc (-Real.pi) Real.pi, F m θ) = _
    simp_rw [← intervalIntegral.integral_of_le hle, hmode]
    simp
  rw [hfinal]
  field_simp [Real.pi_ne_zero]


/-- The comparison coefficient from the finite product, since later factors have
constant term 1 and no effect on this coefficient. -/
noncomputable def b (n : ℕ) : ℤ :=
  PowerSeries.coeff n (∏ j ∈ Finset.range n,
    (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2*j+3)) *
      OMA.S_oeis_a126764.areaGeom (j+1) ^ 3)

/-- The Euler product that has the nonnegative comparison coefficients. -/
noncomputable def positiveProduct (q : ℂ) : ℂ :=
  ∏' j : ℕ, (1 + q ^ (2*j+3)) / (1 - q ^ (j+1)) ^ 3

private theorem norm_pow_lt_one_of_lt_one {q : ℂ} (hq : ‖q‖ < 1)
    {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  simpa only [norm_pow, one_pow] using
    (pow_lt_pow_left₀ hq (norm_nonneg q) hn)

private theorem euler_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : eulerProduct q ≠ 0 := by
  simp only [eulerProduct, sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have hp : q^(n+1) = 1 := by linear_combination -he
    simpa [hp] using norm_pow_lt_one_of_lt_one hq (Nat.succ_ne_zero n)
  · simpa using (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg q) hq)

private theorem multipliable_along {q : ℂ} (hq : ‖q‖ < 1)
    (i : ℕ → ℕ) (hi : Function.Injective i) :
    Multipliable (fun n : ℕ => 1 + q ^ (i n + 1)) := by
  apply multipliable_one_add_of_summable
  have hs := (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
    (show Function.Injective (fun n : ℕ => i n + 1) from fun a b h => hi (Nat.add_right_cancel h))
  simp only [norm_pow]
  exact hs

private theorem multipliable_minus_along {q : ℂ} (hq : ‖q‖ < 1)
    (i : ℕ → ℕ) (hi : Function.Injective i) :
    Multipliable (fun n : ℕ => 1 - q ^ (i n + 1)) := by
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  have hs := (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
    (show Function.Injective (fun n : ℕ => i n + 1) from fun a b h => hi (Nat.add_right_cancel h))
  simp only [norm_neg, norm_pow]
  exact hs

private noncomputable def oddMinus (q : ℂ) : ℂ := ∏' j : ℕ, (1 - q^(2*j+1))
private noncomputable def oddPlus (q : ℂ) : ℂ := ∏' j : ℕ, (1 + q^(2*j+1))

private theorem oddMinus_spec {q : ℂ} (hq : ‖q‖ < 1) :
    oddMinus q * eulerProduct (q^2) = eulerProduct q := by
  have he : Multipliable (fun k : ℕ => 1 - q^(2*k+1)) :=
    multipliable_minus_along hq (fun j : ℕ => 2*j) (by intro i j h; dsimp at h; omega)
  have ho : Multipliable (fun k : ℕ => 1 - q^(2*k+1+1)) :=
    multipliable_minus_along hq (fun j : ℕ => 2*j+1) (by intro i j h; dsimp at h; omega)
  have h := tprod_even_mul_odd (f := fun k : ℕ => 1-q^(k+1)) he ho
  unfold oddMinus eulerProduct
  simpa only [← pow_mul, show ∀ j : ℕ, 2 * j + 1 + 1 = 2 * (j+1) by omega]
    using h

private theorem oddPlus_spec {q : ℂ} (hq : ‖q‖ < 1) :
    oddMinus q * oddPlus q = oddMinus (q^2) := by
  unfold oddMinus oddPlus
  have hm : Multipliable (fun j : ℕ => 1-q^(2*j+1)) :=
    multipliable_minus_along hq (fun j : ℕ => 2*j) (by intro i j h; dsimp at h; omega)
  have hp : Multipliable (fun j : ℕ => 1+q^(2*j+1)) :=
    multipliable_along hq (fun j : ℕ => 2*j) (by intro i j h; dsimp at h; omega)
  rw [← hm.tprod_mul hp]
  congr 1
  ext j
  rw [← pow_mul, Nat.mul_comm 2, pow_mul]
  ring

theorem positiveProduct_eq_euler {q : ℂ} (hq : ‖q‖ < 1) :
    positiveProduct q =
      eulerProduct (q^2)^2 / ((1+q) * eulerProduct q^4 * eulerProduct (q^4)) := by
  have hq2 := norm_pow_lt_one_of_lt_one hq (by decide : (2 : ℕ) ≠ 0)
  have hq4 := norm_pow_lt_one_of_lt_one hq (by decide : (4 : ℕ) ≠ 0)
  have h1 := euler_ne_zero hq
  have h2 := euler_ne_zero hq2
  have h4 := euler_ne_zero hq4
  have hplus : 1 + q ≠ 0 := by
    intro he
    have hh : q = -1 := by linear_combination he
    simp [hh] at hq
  have htail : Multipliable (fun j : ℕ => 1 + q^(2*j+3)) :=
    multipliable_along hq (fun j : ℕ => 2*j+2) (by intro i j h; dsimp at h; omega)
  have hden := ModularForm.multipliable_one_sub_pow hq
  unfold positiveProduct
  rw [htail.tprod_div₀ (hden.pow 3) (by rw [hden.tprod_pow]; exact pow_ne_zero _ h1),
    hden.tprod_pow]
  change _ / eulerProduct q ^ 3 = _
  have ht : oddPlus q = (1+q) * ∏' j : ℕ, (1+q^(2*j+3)) := by
    unfold oddPlus
    rw [tprod_eq_zero_mul']
    · simp only [Nat.mul_zero, zero_add, pow_one, show ∀ j : ℕ, 2*(j+1)+1 = 2*j+3 by omega]
    · simpa only [show ∀ j : ℕ, 2*(j+1)+1 = 2*j+3 by omega] using htail
  have hm := oddMinus_spec hq
  have hm2 := oddMinus_spec hq2
  rw [← pow_mul] at hm2
  have hma : oddMinus q = eulerProduct q / eulerProduct (q^2) :=
    (eq_div_iff h2).2 hm
  have hma2 : oddMinus (q^2) = eulerProduct (q^2) / eulerProduct (q^4) :=
    (eq_div_iff h4).2 hm2
  have hp := oddPlus_spec hq
  rw [ht, hma, hma2] at hp
  have hs : (∏' j : ℕ, (1+q^(2*j+3))) =
      (eulerProduct (q^2)^2) /
        ((1+q) * eulerProduct q * eulerProduct (q^4)) := by
    field_simp at hp ⊢
    linear_combination hp
  rw [hs]
  field_simp

theorem positiveProduct_exp {z : ℂ} (hz : 0 < z.re) :
    positiveProduct (Complex.exp (-z)) = bAtExp z := by
  rw [positiveProduct_eq_euler (by simpa [Complex.norm_exp, Real.exp_lt_one_iff] using hz),
    bAtExp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  norm_num [mul_neg]


private theorem coeff_mul_nonneg {f g : PowerSeries ℤ}
    (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) (hg : ∀ n, 0 ≤ PowerSeries.coeff n g) :
    ∀ n, 0 ≤ PowerSeries.coeff n (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

noncomputable def fullPart (j : ℕ) : PowerSeries ℤ :=
  (1 + (PowerSeries.X : PowerSeries ℤ)^(2*j+3)) *
    OMA.S_oeis_a126764.areaGeom (j+1)^3

private theorem fullPart_nonneg (j n : ℕ) : 0 ≤ PowerSeries.coeff n (fullPart j) := by
  have hd (i : ℕ) : 0 ≤ PowerSeries.coeff i (OMA.S_oeis_a126764.areaGeom (j+1)) := by
    simp only [OMA.S_oeis_a126764.areaGeom, PowerSeries.coeff_mk]
    split <;> decide
  apply coeff_mul_nonneg
  · intro i
    simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    split <;> split <;> decide
  · simp only [pow_succ, pow_zero, one_mul]
    exact coeff_mul_nonneg (coeff_mul_nonneg hd hd) hd

noncomputable def bPrefix (N : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range N, fullPart j

private theorem bPrefix_nonneg (N : ℕ) : ∀ n, 0 ≤ PowerSeries.coeff n (bPrefix N) := by
  induction N with
  | zero => intro n; simp [bPrefix, PowerSeries.coeff_one]; split <;> decide
  | succ N h =>
    unfold bPrefix at *
    rw [Finset.prod_range_succ]
    exact coeff_mul_nonneg h (fullPart_nonneg N)

theorem b_nonneg (n : ℕ) : 0 ≤ b n := bPrefix_nonneg n n

private theorem coeff_mul_congr_right_through {f g h : PowerSeries ℤ} {n : ℕ}
    (hgh : ∀ i ≤ n, PowerSeries.coeff i g = PowerSeries.coeff i h) :
    PowerSeries.coeff n (f*g) = PowerSeries.coeff n (f*h) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hgh _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]

private theorem fullPart_eq_one_low {j n : ℕ} (hn : n ≤ j) :
    PowerSeries.coeff n (fullPart j) = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
  have hgeom (i : ℕ) (hi : i ≤ j) :
      PowerSeries.coeff i (OMA.S_oeis_a126764.areaGeom (j+1)) =
        PowerSeries.coeff i (1 : PowerSeries ℤ) := by
    by_cases h : i = 0
    · subst i
      simp [OMA.S_oeis_a126764.areaGeom, PowerSeries.coeff_one]
    · have h' : ¬ (j+1) ∣ i := fun hd => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
        omega
      simp [OMA.S_oeis_a126764.areaGeom, PowerSeries.coeff_one, h, h']
  have hpow (k i : ℕ) (hi : i ≤ j) :
      PowerSeries.coeff i (OMA.S_oeis_a126764.areaGeom (j+1)^k) =
        PowerSeries.coeff i (1 : PowerSeries ℤ) := by
    induction k generalizing i with
    | zero => simp
    | succ k hk =>
      rw [pow_succ, coeff_mul_congr_right_through (fun a ha => hgeom a (ha.trans hi)),
        mul_one]
      exact hk i hi
  unfold fullPart
  rw [coeff_mul_congr_right_through (fun i hi => hpow 3 i (hi.trans hn)), mul_one,
    map_add, PowerSeries.coeff_X_pow, if_neg (by omega), add_zero]

theorem b_eq_bPrefix {n N : ℕ} (h : n ≤ N) :
    b n = PowerSeries.coeff n (bPrefix N) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [ih, show bPrefix (k+1) = bPrefix k * fullPart k from Finset.prod_range_succ _ _,
      coeff_mul_congr_right_through (fun i hi => fullPart_eq_one_low (hi.trans h)), mul_one]


private def Eval (f : PowerSeries ℤ) (q v : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖((PowerSeries.coeff n f : ℤ) : ℂ) * q^n‖) ∧
    HasSum (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℂ) * q^n) v

private theorem eval_add {f g : PowerSeries ℤ} {q a z : ℂ}
    (hf : Eval f q a) (hg : Eval g q z) : Eval (f+g) q (a+z) := by
  have h (n : ℕ) : ((PowerSeries.coeff n (f+g) : ℤ) : ℂ) * q^n =
      ((PowerSeries.coeff n f : ℤ) : ℂ) * q^n + ((PowerSeries.coeff n g : ℤ) : ℂ) * q^n := by
    simp [add_mul]
  simp_rw [Eval, h]
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_add_le _ _) (hf.1.add hg.1), hf.2.add hg.2⟩

private theorem eval_mul {f g : PowerSeries ℤ} {q a z : ℂ}
    (hf : Eval f q a) (hg : Eval g q z) : Eval (f*g) q (a*z) := by
  have h (n : ℕ) : ((PowerSeries.coeff n (f*g) : ℤ) : ℂ) * q^n =
      ∑ k ∈ Finset.range (n+1),
        (((PowerSeries.coeff k f : ℤ) : ℂ) * q^k) *
        (((PowerSeries.coeff (n-k) g : ℤ) : ℂ) * q^(n-k)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by simpa using hk
    rw [show q^n = q^k * q^(n-k) by rw [← pow_add, Nat.add_sub_of_le hkn] ]
    ring
  simp_rw [Eval, h]
  let F (n : ℕ) := ((PowerSeries.coeff n f : ℤ) : ℂ) * q^n
  let G (n : ℕ) := ((PowerSeries.coeff n g : ℤ) : ℂ) * q^n
  exact ⟨summable_norm_sum_mul_range_of_summable_norm (f := F) (g := G) hf.1 hg.1, by
    rw [← hf.2.tsum_eq, ← hg.2.tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm (f := F) (g := G) hf.1 hg.1⟩

private theorem eval_X_pow (q : ℂ) (d : ℕ) :
    Eval ((PowerSeries.X : PowerSeries ℤ)^d) q (q^d) := by
  have h (n : ℕ) : ((PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ)^d) : ℤ) : ℂ) * q^n =
      if n = d then q^d else 0 := by
    rw [PowerSeries.coeff_X_pow]
    split <;> simp_all
  simp_rw [Eval, h, apply_ite norm, norm_zero]
  exact ⟨(hasSum_ite_eq d ‖q^d‖).summable, hasSum_ite_eq d (q^d)⟩

private theorem eval_one (q : ℂ) : Eval (1 : PowerSeries ℤ) q 1 := by
  simpa using eval_X_pow q 0

private theorem eval_geom {q : ℂ} (hq : ‖q‖ < 1) {d : ℕ} (hd : 0 < d) :
    Eval (OMA.S_oeis_a126764.areaGeom d) q (1/(1-q^d)) := by
  let f (n : ℕ) : ℂ := ((PowerSeries.coeff n (OMA.S_oeis_a126764.areaGeom d) : ℤ) : ℂ) * q^n
  have hinj : Function.Injective (d * · : ℕ → ℕ) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hd h
  have hfs (n : ℕ) : f n = Function.extend (d * ·) (fun k : ℕ => (q^d)^k) 0 n := by
    by_cases h : d ∣ n
    · obtain ⟨k, rfl⟩ := h
      rw [hinj.extend_apply]
      simp [f, OMA.S_oeis_a126764.areaGeom, pow_mul]
    · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range, dvd_def, eq_comm] using h)]
      simp [f, OMA.S_oeis_a126764.areaGeom, h]
  have hnorm (n : ℕ) : ‖f n‖ =
      Function.extend (d * ·) (fun k : ℕ => ‖q^d‖^k) 0 n := by
    by_cases h : d ∣ n
    · obtain ⟨k, rfl⟩ := h
      rw [hinj.extend_apply, hfs, hinj.extend_apply, norm_pow]
    · have h' : n ∉ Set.range (d * · : ℕ → ℕ) := by simpa [Set.mem_range, dvd_def, eq_comm] using h
      rw [Function.extend_apply' _ _ _ h', hfs, Function.extend_apply' _ _ _ h']
      simp
  have hqd := norm_pow_lt_one_of_lt_one hq hd.ne'
  constructor
  · change Summable (fun n => ‖f n‖)
    simp_rw [hnorm]
    exact (hasSum_extend_zero hinj).2
      (summable_geometric_of_lt_one (norm_nonneg _) hqd).hasSum |>.summable
  · change HasSum (fun n => f n) _
    simp_rw [hfs]
    exact (hasSum_extend_zero hinj).2 (by simpa [one_div] using hasSum_geometric_of_norm_lt_one hqd)

private theorem eval_bPrefix {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    Eval (bPrefix N) q (∏ j ∈ Finset.range N, (1+q^(2*j+3))/(1-q^(j+1))^3) := by
  induction N with
  | zero => simpa [bPrefix] using eval_one q
  | succ N ih =>
    rw [bPrefix, Finset.prod_range_succ, Finset.prod_range_succ]
    change Eval (bPrefix N * fullPart N) q _
    apply eval_mul ih
    have hd := eval_geom hq (Nat.succ_pos N)
    convert eval_mul (eval_add (eval_one q) (eval_X_pow q (2*N+3)))
      (eval_mul (eval_mul hd hd) hd) using 1
    · unfold fullPart
      rw [pow_succ _ 2, pow_succ _ 1, pow_one]
    · rw [div_eq_mul_inv, ← inv_pow, one_div, pow_succ _ 2, pow_succ _ 1, pow_one]


theorem tendsto_positiveProduct {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, (1+q^(2*j+3))/(1-q^(j+1))^3)
      Filter.atTop (nhds (positiveProduct q)) := by
  have ht : Multipliable (fun j : ℕ => 1+q^(2*j+3)) :=
    multipliable_along hq (fun j => 2*j+2) (by intro i j h; dsimp at h; omega)
  have hd := ModularForm.multipliable_one_sub_pow hq
  have h := ht.div₀ (hd.pow 3)
    (by rw [hd.tprod_pow]; exact pow_ne_zero 3 (euler_ne_zero hq))
  exact h.hasProd.tendsto_prod_nat

private theorem coeff_bPrefix_le_succ (N n : ℕ) :
    PowerSeries.coeff n (bPrefix N) ≤ PowerSeries.coeff n (bPrefix (N+1)) := by
  have hnon (k : ℕ) : 0 ≤ PowerSeries.coeff k (fullPart N - 1) := by
    by_cases h : k = 0
    · subst k
      rw [map_sub, fullPart_eq_one_low (Nat.zero_le N), sub_self]
    · simpa [map_sub, PowerSeries.coeff_one, h] using fullPart_nonneg N k
  have h := coeff_mul_nonneg (bPrefix_nonneg N) hnon n
  rw [mul_sub, mul_one, map_sub, sub_nonneg] at h
  change _ ≤ PowerSeries.coeff n (∏ j ∈ Finset.range (N+1), fullPart j)
  rwa [Finset.prod_range_succ]

private theorem coeff_bPrefix_le_b (N n : ℕ) :
    PowerSeries.coeff n (bPrefix N) ≤ b n := by
  rw [b_eq_bPrefix (Nat.le_max_right N n)]
  exact monotone_nat_of_le_succ (fun k => coeff_bPrefix_le_succ k n) (Nat.le_max_left N n)

theorem b_summable {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (b n : ℝ) * r^n) := by
  have hr' : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg hr] using hr1
  let g (N : ℕ) : ℝ :=
    (∏ j ∈ Finset.range N, (1+(r : ℂ)^(2*j+3))/(1-(r : ℂ)^(j+1))^3).re
  have hg : Filter.Tendsto g Filter.atTop (nhds (positiveProduct r).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_positiveProduct hr')
  obtain ⟨M, hM⟩ := hg.bddAbove_range
  apply summable_of_sum_range_le (fun n => mul_nonneg (by exact_mod_cast b_nonneg n) (pow_nonneg hr _))
      (c := M)
  intro N
  have hsum : HasSum (fun n => ((PowerSeries.coeff n (bPrefix N) : ℤ) : ℝ) * r^n) (g N) := by
    simpa only [g, Complex.reCLM_apply, ← Complex.ofReal_intCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.reCLM.hasSum (eval_bPrefix hr' N).2
  calc
    _ = ∑ n ∈ Finset.range N, ((PowerSeries.coeff n (bPrefix N) : ℤ) : ℝ) * r^n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [b_eq_bPrefix (Finset.mem_range.mp hn).le]
    _ ≤ g N := sum_le_hasSum _ (fun n _ =>
      mul_nonneg (by exact_mod_cast bPrefix_nonneg N n) (pow_nonneg hr _)) hsum
    _ ≤ M := hM (Set.mem_range_self N)

theorem positiveProduct_hasSum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (b n : ℂ) * q^n) (positiveProduct q) := by
  have hs := b_summable (norm_nonneg q) hq
  have hnorm (N n : ℕ) : ‖((PowerSeries.coeff n (bPrefix N) : ℤ) : ℂ) * q ^ n‖ =
      ((PowerSeries.coeff n (bPrefix N) : ℤ) : ℝ) * ‖q‖ ^ n := by
    rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real,
      Real.norm_of_nonneg (by exact_mod_cast bPrefix_nonneg N n)]
  have hlim := tendsto_tsum_of_dominated_convergence (f := fun N n =>
      ((PowerSeries.coeff n (bPrefix N) : ℤ) : ℂ) * q ^ n)
      (g := fun n => (b n : ℂ) * q^n) (𝓕 := Filter.atTop) hs
    (fun n => tendsto_const_nhds.congr' <| (Filter.eventually_ge_atTop n).mono
      (fun N hN => by rw [b_eq_bPrefix hN]))
    (Filter.Eventually.of_forall fun N n => by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast coeff_bPrefix_le_b N n) (by positivity))
  have hp := (tendsto_positiveProduct hq).congr' (Filter.Eventually.of_forall fun N =>
    (eval_bPrefix hq N).2.tsum_eq.symm)
  have he : (∑' n : ℕ, (b n : ℂ) * q^n) = positiveProduct q := tendsto_nhds_unique hlim hp
  have hnormb : Summable (fun n : ℕ => ‖(b n : ℂ) * q ^ n‖) := by
    have hnorm' (n : ℕ) : ‖(b n : ℂ) * q ^ n‖ = (b n : ℝ) * ‖q‖^n := by
      rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real,
        Real.norm_of_nonneg (by exact_mod_cast b_nonneg n)]
    simpa only [hnorm'] using hs
  exact he ▸ hnormb.of_norm.hasSum


theorem b_zero : b 0 = 1 := by simp [b]

theorem one_le_positiveProduct_real {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ (positiveProduct (r : ℂ)).re := by
  have hq : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg hr] using hr1
  have hsum : HasSum (fun n => (b n : ℝ) * r^n) (positiveProduct (r : ℂ)).re := by
    simpa only [Complex.reCLM_apply, ← Complex.ofReal_intCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.reCLM.hasSum (positiveProduct_hasSum hq)
  simpa [b_zero] using sum_le_hasSum {0}
    (fun n _ => mul_nonneg (by exact_mod_cast b_nonneg n) (pow_nonneg hr _)) hsum

theorem bAtExp_real_pos {t : ℝ} (ht : 0 < t) :
    0 < (bAtExp (t : ℂ)).re := by
  rw [← positiveProduct_exp (by simpa using ht), ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact zero_lt_one.trans_le (one_le_positiveProduct_real (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)))

theorem b_circle {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (b n : ℝ) * Real.exp (-(n : ℝ) * t) =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
        (bAtExp ((t : ℂ) - (θ : ℂ) * Complex.I) *
          Complex.exp (-(n : ℂ) * θ * Complex.I)).re := by
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hs : Summable (fun m : ℕ => ‖(b m : ℝ) * r^m‖) := by
    have hnorm' (m : ℕ) : ‖(b m : ℝ) * r^m‖ = (b m : ℝ) * r^m :=
      Real.norm_of_nonneg (mul_nonneg (by exact_mod_cast b_nonneg m) (pow_nonneg hr.le m))
    simpa only [hnorm'] using b_summable hr.le hr1
  have hB (θ : ℝ) : HasSum (fun m : ℕ => ((b m : ℝ) : ℂ) *
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m)
        (positiveProduct ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    simp only [Complex.ofReal_intCast]
    apply positiveProduct_hasSum
    simpa [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.norm_real, abs_of_pos hr]
  have hc := circle_coefficient hs hB n
  have hq (θ : ℝ) :
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (-((t : ℂ) - (θ : ℂ) * Complex.I)) := by
    simp only [r, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add, neg_sub]
    congr 1
    ring
  have hp (θ : ℝ) :
      positiveProduct ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        bAtExp ((t : ℂ) - (θ : ℂ) * Complex.I) := by
    rw [hq, positiveProduct_exp]
    simpa [Complex.mul_re] using ht
  simp_rw [hp, r, ← Real.exp_nat_mul] at hc
  simpa only [mul_neg, neg_mul] using hc


end LConvexAnalytic

end

section

open Filter Topology MeasureTheory

namespace LConvexSaddle

/-- The saddle phase after setting t = s² and theta = s³ u. -/
noncomputable def phase (s γ u : ℝ) : ℂ :=
  Complex.exp ((-(γ * u ^ 2) : ℝ) / (1 - Complex.I * (s * u : ℝ)))

private lemma line_ne_zero (v : ℝ) : (1 - Complex.I * (v : ℂ)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [Complex.mul_re] at this

/-- The exact cancellation of the Fourier oscillation at the saddle. -/
theorem saddle_identity {s : ℝ} (hs : s ≠ 0) (γ u : ℝ) :
    (γ : ℂ) / ((s : ℂ)^2 - Complex.I * (s:ℂ)^3 * u) -
      γ / (s:ℂ)^2 - Complex.I * (γ / (s:ℂ)^4) * ((s:ℂ)^3 * u) =
      (-(γ * u^2) : ℝ) / (1 - Complex.I * (s*u:ℝ)) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hd := line_ne_zero (s*u)
  push_cast at hd ⊢
  have heq : (s:ℂ)^2 - Complex.I * (s:ℂ)^3 * u =
      (s:ℂ)^2 * (1 - Complex.I * ((s:ℂ)*u)) := by ring
  rw [heq]
  generalize he : 1 - Complex.I * ((s:ℂ)*u) = d at *
  field_simp [hs', hd]
  subst d
  ring_nf
  simp [Complex.I_sq]


theorem norm_phase (s γ u : ℝ) :
    ‖phase s γ u‖ = Real.exp (-(γ*u^2)/(1+(s*u)^2)) := by
  unfold phase
  rw [Complex.norm_exp, Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  congr 1
  ring

theorem norm_phase_le {s γ u : ℝ} (hγ : 0 < γ) (h : |s*u| ≤ 1) :
    ‖phase s γ u‖ ≤ Real.exp (-(γ/2)*u^2) := by
  rw [norm_phase, Real.exp_le_exp]
  apply (div_le_iff₀ (by positivity : 0 < 1 + (s*u)^2)).mpr
  have hv : (s*u)^2 ≤ 1 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg (s*u)) h 2
  nlinarith [mul_nonneg (mul_nonneg hγ.le (sq_nonneg u)) (sub_nonneg.mpr hv)]

theorem phase_limit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (γ u : ℝ) :
    Tendsto (fun n => phase (s n) γ u) atTop (𝓝 (Real.exp (-(γ*u^2)) : ℂ)) := by
  have hsu : Tendsto (fun n => (↑(s n * u) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hs.mul_const u)
  have hden : Tendsto (fun n => (1:ℂ) - Complex.I*(s n*u:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ))).sub (hsu.const_mul Complex.I)
  have he := Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := ((-(γ*u^2):ℝ):ℂ))).div hden one_ne_zero)
  simpa only [Function.comp_def, Pi.div_apply, phase, div_one, ← Complex.ofReal_exp] using he

/-- For a bounded amplitude on the central arc, the normalized real Fourier
integral tends to the Gaussian mass. The amplitude can include the eta remainder. -/
theorem central_integral {s : ℕ → ℝ} {γ C : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hγ : 0 < γ) (hC : 0 ≤ C)
    (amp : ℕ → ℝ → ℂ)
    (hamp : ∀ u, Tendsto (fun n => amp n u) atTop (𝓝 1))
    (hbound : ∀ᶠ n in atTop, ∀ u, |s n * u| ≤ 1 → ‖amp n u‖ ≤ C)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun u => if |s n * u| ≤ 1 then (amp n u * phase (s n) γ u).re else 0) volume) :
    Tendsto (fun n => ∫ u, if |s n * u| ≤ 1 then
      (amp n u * phase (s n) γ u).re else 0) atTop (𝓝 (Real.sqrt (Real.pi / γ))) := by
  rw [← integral_gaussian γ]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => C * Real.exp (-(γ/2) * u^2)) hmeas
  · filter_upwards [hbound] with n hn
    apply ae_of_all
    intro u
    split_ifs with hu
    · exact le_trans (Complex.abs_re_le_norm _) (by
        rw [norm_mul]
        exact mul_le_mul (hn u hu) (norm_phase_le hγ hu) (norm_nonneg _) hC)
    · simp [mul_nonneg hC (Real.exp_pos _).le]
  · exact (integrable_exp_neg_mul_sq (by positivity : 0 < γ/2)).const_mul _
  · apply ae_of_all
    intro u
    have hsu : Tendsto (fun n => |s n * u|) atTop (𝓝 0) := by simpa using (hs.mul_const u).abs
    have he : ∀ᶠ n in atTop, |s n * u| ≤ 1 :=
      hsu.eventually_le_const zero_lt_one
    have hp := Complex.continuous_re.continuousAt.tendsto.comp ((hamp u).mul (phase_limit hs γ u))
    simp only [Function.comp_def, one_mul, Complex.ofReal_re] at hp
    rw [neg_mul]
    apply hp.congr'
    filter_upwards [he] with n hn
    rw [if_pos hn]

end LConvexSaddle

end

section

open scoped BigOperators Topology
open Filter
namespace LConvex

theorem outerArc_factor {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (x : ℝ) :
    (1 - u) / ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ ≤
      Real.exp (-u * (1 - Real.cos x) / 4) := by
  let z : ℂ := (u : ℂ) * Complex.exp ((x : ℂ) * Complex.I)
  have hz : ‖z‖ = u := by
    simp [z, Complex.norm_exp, abs_of_nonneg hu]
  have hzr : z.re = u * Real.cos x := by
    simp [z, Complex.exp_ofReal_mul_I, Complex.mul_re, -Complex.ofReal_cos]
  have hd : 0 < ‖1 - z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h' : (1 : ℂ) = z := sub_eq_zero.mp h
    have hh := congrArg norm h'
    rw [norm_one, hz] at hh
    linarith
  have hD : ‖1 - z‖ ^ 2 = (1-u)^2 + 2*u*(1-Real.cos x) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_one, hz]
    simp [hzr]
    ring
  have hnorm : ‖1 - z‖ ≤ 2 := by
    calc
      ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one, hz]; linarith
  have hC : 0 ≤ u*(1-Real.cos x) := mul_nonneg hu (sub_nonneg.mpr (Real.cos_le_one x))
  have hsq : ((1-u) / ‖1-z‖)^2 ≤ 1 - u*(1-Real.cos x)/2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h := mul_nonneg hC (show 0 ≤ 4 - ‖1-z‖^2 by nlinarith)
    nlinarith
  change (1-u) / ‖1-z‖ ≤ _
  have hEXP := Real.add_one_le_exp (-u*(1-Real.cos x)/2)
  have he : (Real.exp (-u*(1-Real.cos x)/4)) ^ 2 =
      Real.exp (-u*(1-Real.cos x)/2) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hsq' : ((1-u) / ‖1-z‖)^2 ≤ (Real.exp (-u*(1-Real.cos x)/4))^2 := by
    rw [he]
    linarith
  have hp := Real.exp_pos (-u*(1-Real.cos x)/4)
  nlinarith [div_nonneg (sub_nonneg.mpr hu1.le) hd.le]

theorem outerArc_optional {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    ‖(1 : ℂ) + (u : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ / (1+u) ≤ 1 := by
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [norm_mul, Complex.norm_exp, abs_of_nonneg hu] using
    (norm_add_le (1 : ℂ) ((u : ℂ) * Complex.exp ((x : ℂ) * Complex.I)))


theorem outerArc_cos_bound {x : ℝ} (hx : |x| ≤ Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1]
  have habs : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h := Real.mul_le_sin (abs_nonneg (x / 2)) habs
  have hs : Real.sin |x / 2| ≤ |Real.sin (x / 2)| := by
    rcases le_or_gt 0 (x / 2) with hp | hn
    · simpa only [abs_of_nonneg hp] using le_abs_self (Real.sin (x / 2))
    · rw [abs_of_neg hn, Real.sin_neg]
      exact neg_le_abs _
  have hsq := pow_le_pow_left₀
    (show 0 ≤ 2 / Real.pi * |x / 2| by positivity [Real.pi_pos])
    (h.trans hs) 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  rw [div_pow, div_pow] at hsq
  have he : (2 : ℝ) * ((2 : ℝ)^2 / Real.pi^2 * (x^2 / (2 : ℝ)^2)) =
      2 * x^2 / Real.pi^2 := by ring
  rw [← he]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

theorem outerArc_sum_lower {r t x : ℝ} (hrt : 1 - r ≤ t) (hr : (1/2 : ℝ) ≤ r)
    (hr1 : r < 1) (ht : 0 < t) (htx : t ≤ |x|) (hx : |x| ≤ Real.pi) :
    1 / ((Real.pi ^ 2 + 4) * t) ≤
      r * (1 + r) * (1 - Real.cos x) /
        ((1-r) * ((1-r)^2 + 2*r*(1-Real.cos x))) := by
  let a := 1 - Real.cos x
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.cos_le_one x)
  have hp : 0 < Real.pi ^ 2 := by positivity [Real.pi_pos]
  have hta : t^2 ≤ Real.pi ^ 2 * a / 2 := by
    have hsq := pow_le_pow_left₀ ht.le htx 2
    rw [sq_abs] at hsq
    have hh := (div_le_iff₀ hp).mp (outerArc_cos_bound hx)
    nlinarith
  have hd : 0 < (1-r)^2 + 2*r*a := by positivity
  have hD : (1-r)^2 + 2*r*a ≤ (Real.pi^2 + 4) * a / 2 := by
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hr1.le) hrt 2
    nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) ha]
  change _ ≤ r * (1+r) * a / ((1-r) * ((1-r)^2 + 2*r*a))
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr hr1) hd)).mpr
  have hrp : 1 / 2 ≤ r * (1+r) := by nlinarith
  calc
    (1 / ((Real.pi^2+4)*t)) * ((1-r)*((1-r)^2+2*r*a))
      ≤ (1 / ((Real.pi^2+4)*t)) * (t * ((Real.pi^2+4)*a/2)) := by
        gcongr
    _ = a / 2 := by field_simp [ne_of_gt ht, show Real.pi^2 + 4 ≠ 0 by positivity]
    _ ≤ r*(1+r)*a := by nlinarith [mul_le_mul_of_nonneg_right hrp ha]


theorem outerArc_geometric {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    HasSum (fun j : ℕ => r ^ j * (1 - Real.cos ((j : ℝ) * x)))
      (r * (1+r) * (1-Real.cos x) / ((1-r) * ((1-r)^2+2*r*(1-Real.cos x)))) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by simp [z, Complex.norm_exp, abs_of_nonneg hr]
  have hzr : z.re = r * Real.cos x := by
    simp [z, Complex.exp_ofReal_mul_I, Complex.mul_re, -Complex.ofReal_cos]
  have hD : Complex.normSq (1-z) = (1-r)^2 + 2*r*(1-Real.cos x) := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_one, hz]
    simp [hzr]
    ring
  have hzpow (j : ℕ) : (z^j).re = r^j * Real.cos ((j : ℝ) * x) := by
    simp only [z, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [← Complex.exp_nat_mul]
    rw [← mul_assoc]
    have he : (j : ℂ) * (x : ℂ) = (((j : ℝ) * x : ℝ) : ℂ) := by push_cast; rfl
    rw [he]
    rw [Complex.exp_ofReal_mul_I]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have hZ := Complex.hasSum_re (hasSum_geometric_of_norm_lt_one (hz ▸ hr1))
  have hR := hasSum_geometric_of_norm_lt_one (show ‖r‖ < 1 by
    simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)
  have h := hR.sub hZ
  simp only [hzpow, Complex.inv_re, Complex.sub_re, Complex.one_re, hzr, hD] at h
  have he : r * (1+r) * (1-Real.cos x) / ((1-r) * ((1-r)^2+2*r*(1-Real.cos x))) =
      (1-r)⁻¹ - (1-r*Real.cos x) / ((1-r)^2 + 2*r*(1-Real.cos x)) := by
    have hpos : 0 < (1-r)^2 + 2*r*(1-Real.cos x) := by
      have hC := Real.cos_le_one x
      positivity
    have hden : 1 - r * Real.cos x * 2 + r ^ 2 ≠ 0 := by
      convert ne_of_gt hpos using 1; ring
    field_simp [ne_of_gt (sub_pos.mpr hr1), ne_of_gt hpos, hden]
    linear_combination mul_inv_cancel₀ hden
  rw [he]
  exact h.congr_fun (fun j => by rw [mul_sub, mul_one])

theorem outerArc_product_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x : ℝ)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j) :
    (∏ j ∈ s, (1 - r^j) /
      ‖(1 : ℂ) - (r^j : ℝ) * Complex.exp (((j : ℝ) * x : ℝ) * Complex.I)‖) ≤
      Real.exp (∑ j ∈ s, -r^j * (1-Real.cos ((j : ℝ)*x))/4) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro j hj
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hr1.le)) (norm_nonneg _)
  · intro j hj
    exact outerArc_factor (pow_nonneg hr _) (pow_lt_one₀ hr hr1 (Nat.ne_of_gt (hs j hj))) _


/-- The limit of normalized Euler partial products is exponentially small on the outer arc. -/
theorem outerArc_limit {r t x p : ℝ} (hrt : 1-r ≤ t) (hr : (1/2 : ℝ) ≤ r)
    (hr1 : r < 1) (ht : 0 < t) (htx : t ≤ |x|) (hx : |x| ≤ Real.pi)
    (hlim : Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N,
      (1-r^(j+1)) / ‖(1 : ℂ) - (r^(j+1) : ℝ) *
        Complex.exp (((((j+1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I)‖)
      atTop (𝓝 p)) :
    p ≤ Real.exp (-(1 / ((Real.pi^2+4)*t)) / 4) := by
  let s (j : ℕ) := r^j * (1-Real.cos ((j : ℝ)*x))
  let a := r * (1+r) * (1-Real.cos x) / ((1-r) * ((1-r)^2 + 2*r*(1-Real.cos x)))
  have hnonneg : 0 ≤ r := by linarith
  have hsum : HasSum s a := outerArc_geometric hnonneg hr1 x
  have hshift : HasSum (fun j : ℕ => s (j+1)) a := by
    simpa [s] using (hasSum_nat_add_iff' 1).mpr hsum
  have hExp : Tendsto (fun N : ℕ => Real.exp (-(∑ j ∈ Finset.range N, s (j+1))/4))
      atTop (𝓝 (Real.exp (-a/4))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hshift.tendsto_sum_nat.neg.div_const 4)
  have hP : p ≤ Real.exp (-a/4) := by
    apply le_of_tendsto_of_tendsto' hlim hExp
    intro N
    have hsum_eq : -(∑ j ∈ Finset.range N, s (j+1))/4 =
        ∑ j ∈ Finset.range N, -s (j+1)/4 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum_eq, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro j hj
      exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hnonneg hr1.le)) (norm_nonneg _)
    · intro j hj
      simpa only [s, neg_mul] using outerArc_factor (pow_nonneg hnonneg (j+1))
        (pow_lt_one₀ hnonneg hr1 (Nat.succ_ne_zero j)) (((j+1 : ℕ) : ℝ)*x)
  refine hP.trans (Real.exp_le_exp.mpr ?_)
  have h := outerArc_sum_lower hrt hr hr1 ht htx hx
  change _ ≤ a at h
  linarith

end LConvex

end

section

open Filter Topology MeasureTheory
open LConvexSaddle LConvexAnalytic

namespace LConvexSaddleAssembly

noncomputable def point (s u : ℝ) : ℂ :=
  (s : ℂ)^2 - Complex.I * (s : ℂ)^3 * (u : ℂ)

noncomputable def shape (s u : ℝ) : ℂ :=
  1 - Complex.I * ((s * u : ℝ) : ℂ)

noncomputable def amp (s u : ℝ) : ℂ :=
  (bAtExp (point s u) / bLeading (point s u)) * Complex.sqrt (shape s u)^3

theorem point_re (s u : ℝ) : (point s u).re = s^2 := by
  unfold point
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.sub_re]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]

theorem point_im (s u : ℝ) : (point s u).im = -(s^3*u) := by
  unfold point
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.sub_im]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]

def wedge : Set ℂ := {z | 0 < z.re ∧ |z.im| ≤ z.re}

theorem wedge_point {s u : ℝ} (hs : 0 < s) (hu : |s*u| ≤ 1) : point s u ∈ wedge := by
  change 0 < (point s u).re ∧ |(point s u).im| ≤ (point s u).re
  rw [point_re, point_im, abs_neg, show s^3*u = s^2*(s*u) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg s)]
  exact ⟨by positivity, by simpa using mul_le_mul_of_nonneg_left hu (sq_nonneg s)⟩

theorem leading_on_wedge :
    Tendsto (fun z : ℂ => bAtExp z / bLeading z) (𝓝[wedge] 0) (𝓝 1) := by
  have h := self_mem_nhdsWithin (a := (0 : ℂ)) (s := wedge)
  apply b_sector_leading 1 (by simpa only [Tendsto, Filter.map_id] using nhdsWithin_le_nhds (s := wedge) (a := (0 : ℂ)))
  · filter_upwards [h] with z hz
    exact hz.1
  · filter_upwards [h] with z hz
    simpa only [one_mul] using hz.2

theorem point_limit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => point (s n) u) atTop (𝓝 0) := by
  have hc : Continuous (fun s => point s u) := by unfold point; fun_prop
  have h := hc.continuousAt.tendsto.comp hs
  simpa [Function.comp_def, point] using h

theorem amp_limit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < s n) (u : ℝ) :
    Tendsto (fun n => amp (s n) u) atTop (𝓝 1) := by
  have hu : Tendsto (fun n => |s n*u|) atTop (𝓝 0) := by simpa using (hs.mul_const u).abs
  have hw : Tendsto (fun n => point (s n) u) atTop (𝓝[wedge] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨point_limit hs u, ?_⟩
    filter_upwards [hpos, hu.eventually_le_const zero_lt_one] with n hp ha
    exact wedge_point hp ha
  have hshape : Tendsto (fun n => shape (s n) u) atTop (𝓝 1) := by
    have hc : Continuous (fun s => shape s u) := by unfold shape; fun_prop
    simpa [Function.comp_def, shape] using hc.continuousAt.tendsto.comp hs
  have hsqrt : ContinuousAt Complex.sqrt (1 : ℂ) := by
    unfold Complex.sqrt
    exact continuousAt_cpow_const (by simp)
  have hp := (leading_on_wedge.comp hw).mul ((hsqrt.tendsto.comp hshape).pow 3)
  simpa [amp, Function.comp_def, Complex.sqrt] using hp


private theorem shape_re (s u : ℝ) : (shape s u).re = 1 := by
  simp [shape, Complex.mul_re]

private theorem shape_sq (s u : ℝ) : Complex.sqrt (shape s u)^2 = shape s u := by
  have hz : shape s u ≠ 0 := by
    intro h
    have hh := shape_re s u
    rw [h, Complex.zero_re] at hh
    norm_num at hh
  unfold Complex.sqrt
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  have he : (2 : ℂ) * (Complex.log (shape s u) * 2⁻¹) = Complex.log (shape s u) := by ring
  rw [Nat.cast_ofNat, he, Complex.exp_log hz]

private theorem shape_norm {s u : ℝ} (hu : |s*u| ≤ 1) : ‖shape s u‖ ≤ 2 := by
  unfold shape
  calc
    ‖(1 : ℂ) - Complex.I * ((s * u : ℝ) : ℂ)‖ ≤
      ‖(1 : ℂ)‖ + ‖Complex.I * ((s * u : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_one]
      linarith

theorem amp_bounded {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < s n) :
    ∀ᶠ n in atTop, ∀ u, |s n*u| ≤ 1 → ‖amp (s n) u‖ ≤ 16 := by
  have hnorm := leading_on_wedge.norm
  rw [norm_one] at hnorm
  have he := hnorm.eventually_le_const (show (1 : ℝ) < 2 by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at he
  obtain ⟨ε, hε, he⟩ := he
  have hs2 : Tendsto (fun n => 2*(s n)^2) atTop (𝓝 0) := by simpa using (hs.pow 2).const_mul 2
  filter_upwards [hpos, hs2.eventually_lt_const hε] with n hn hnε u hu
  have hp : point (s n) u = ((s n)^2 : ℝ) * shape (s n) u := by
    unfold point shape
    push_cast
    ring
  have hm : point (s n) u ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (shape_norm hu) (sq_nonneg _)).trans_lt
      (by simpa only [mul_comm] using hnε)
  have hR := he _ hm (wedge_point hn hu)
  have hS : ‖Complex.sqrt (shape (s n) u)‖ ≤ 2 := by
    have hsq := congrArg norm (shape_sq (s n) u)
    rw [norm_pow] at hsq
    nlinarith [shape_norm hu, norm_nonneg (Complex.sqrt (shape (s n) u))]
  unfold amp
  rw [norm_mul, norm_pow]
  calc
    _ ≤ 2 * 2^3 := mul_le_mul hR (pow_le_pow_left₀ (norm_nonneg _) hS 3) (by positivity) (by norm_num)
    _ = 16 := by norm_num

/-- Sector asymptotics give the central Gaussian integral for this quotient. -/
theorem central_eta_integral_of_measurable {s : ℕ → ℝ} {γ : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < s n) (hγ : 0 < γ)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun u => if |s n * u| ≤ 1 then (amp (s n) u * phase (s n) γ u).re else 0) volume) :
    Tendsto (fun n => ∫ u, if |s n * u| ≤ 1 then
      (amp (s n) u * phase (s n) γ u).re else 0) atTop (𝓝 (Real.sqrt (Real.pi / γ))) :=
  central_integral hs hγ (by norm_num : (0 : ℝ) ≤ 16) (fun n => amp (s n))
    (amp_limit hs hpos) (amp_bounded hs hpos) hmeas


private theorem continuous_euler_on_line {s : ℝ} (hs : 0 < s) {d : ℝ} (hd : 0 < d) :
    Continuous (fun u : ℝ => eulerProduct (Complex.exp (-((d : ℂ) * point s u)))) := by
  let q (u : ℝ) := Complex.exp (-((d : ℂ) * point s u))
  have hq : Continuous q := by unfold q point; fun_prop
  have he : ContinuousOn eulerProduct (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  apply continuous_iff_continuousAt.mpr
  intro u
  have hqB : q u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖Complex.exp (-((d : ℂ) * point s u))‖ < 1
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, point_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  exact (he.continuousAt (Metric.isOpen_ball.mem_nhds hqB)).comp hq.continuousAt

private theorem continuous_b_on_line {s : ℝ} (hs : 0 < s) :
    Continuous (fun u : ℝ => bAtExp (point s u)) := by
  have h₁ := continuous_euler_on_line hs (show (0 : ℝ) < 1 by norm_num)
  have h₂ := continuous_euler_on_line hs (show (0 : ℝ) < 2 by norm_num)
  have h₄ := continuous_euler_on_line hs (show (0 : ℝ) < 4 by norm_num)
  have hq : Continuous (fun u : ℝ => Complex.exp (-point s u)) := by unfold point; fun_prop
  have hqn (u : ℝ) : ‖Complex.exp (-point s u)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, point_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  have h4q (u : ℝ) : ‖Complex.exp (-(4 * point s u))‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, show (4 : ℂ) = ((4 : ℝ) : ℂ) from rfl,
      Complex.re_ofReal_mul, point_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  have he {q : ℂ} (hq : ‖q‖ < 1) : eulerProduct q ≠ 0 := by
    simp only [eulerProduct, sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro n hn
      have hn' : q^(n+1) = 1 := by linear_combination -hn
      have hn'' := congrArg norm hn'
      rw [norm_pow, norm_one] at hn''
      exact (ne_of_lt (pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n))) hn''
    · simpa using (summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hqplus (u : ℝ) : 1 + Complex.exp (-point s u) ≠ 0 := by
    intro h
    have hz : Complex.exp (-point s u) = -1 := by linear_combination h
    have hh := hqn u
    rw [hz, norm_neg, norm_one] at hh
    exact (lt_irrefl _ hh)
  unfold bAtExp
  apply (h₂.pow 2).div ?_ ?_
  · exact ((continuous_const.add hq).mul ((by simpa only [Complex.ofReal_one, one_mul] using h₁ :
      Continuous (fun u : ℝ => eulerProduct (Complex.exp (-point s u)))).pow 4)).mul h₄
  · intro u
    exact mul_ne_zero (mul_ne_zero (hqplus u) (pow_ne_zero _ (he (hqn u)))) (he (h4q u))


private theorem continuous_leading_on_line {s : ℝ} (hs : 0 < s) :
    Continuous (fun u : ℝ => bLeading (point s u)) := by
  have hp : Continuous (fun u => point s u) := by unfold point; fun_prop
  have hS : Continuous (fun u : ℝ => Complex.sqrt (point s u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (Complex.differentiableAt_sqrt (Complex.mem_slitPlane_iff.mpr
      (Or.inl (by rw [point_re]; positivity)))).continuousAt.comp hp.continuousAt
  have hD : ∀ u : ℝ, (24 : ℂ) * point s u ≠ 0 := by
    intro u
    apply mul_ne_zero (by norm_num)
    intro hz
    have hh := point_re s u
    rw [hz, Complex.zero_re] at hh
    exact (ne_of_gt (pow_pos hs 2)) hh.symm
  unfold bLeading
  have he : Continuous (fun u : ℝ => 13 * (Real.pi : ℂ)^2 / (24 * point s u)) :=
    continuous_const.div (hp.const_mul 24) hD
  exact ((hS.pow 3).div_const _).mul (Complex.continuous_exp.comp he)

private theorem leading_ne_zero_on_line {s : ℝ} (hs : 0 < s) (u : ℝ) :
    bLeading (point s u) ≠ 0 := by
  have hp : point s u ≠ 0 := by
    intro hz
    have hh := point_re s u
    rw [hz, Complex.zero_re] at hh
    exact (ne_of_gt (pow_pos hs 2)) hh.symm
  have hc : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  unfold bLeading Complex.sqrt
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hp)))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hc)))))
    (Complex.exp_ne_zero _)

private theorem continuous_shape_sqrt (s : ℝ) :
    Continuous (fun u : ℝ => Complex.sqrt (shape s u)) := by
  have hS : Continuous (fun u => shape s u) := by unfold shape; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (Complex.differentiableAt_sqrt (Complex.mem_slitPlane_iff.mpr
    (Or.inl (by rw [shape_re]; norm_num)))).continuousAt.comp hS.continuousAt

private theorem continuous_amp {s : ℝ} (hs : 0 < s) :
    Continuous (amp s) := by
  exact ((continuous_b_on_line hs).div (continuous_leading_on_line hs)
    (leading_ne_zero_on_line hs)).mul ((continuous_shape_sqrt s).pow 3)

private theorem continuous_phase (s γ : ℝ) : Continuous (phase s γ) := by
  have hS : Continuous (shape s) := by unfold shape; fun_prop
  have hN : Continuous (fun u : ℝ => ((-(γ*u^2) : ℝ) : ℂ)) := by fun_prop
  have hD (u : ℝ) : shape s u ≠ 0 := by
    intro hz
    have h := shape_re s u
    rw [hz, Complex.zero_re] at h
    norm_num at h
  exact Complex.continuous_exp.comp (hN.div hS hD)

/-- The concrete normalized amplitude yields the Gaussian integral. -/
theorem central_eta_integral {s : ℕ → ℝ} {γ : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < s n) (hγ : 0 < γ) :
    Tendsto (fun n => ∫ u, if |s n * u| ≤ 1 then
      (amp (s n) u * phase (s n) γ u).re else 0) atTop (𝓝 (Real.sqrt (Real.pi / γ))) := by
  apply central_eta_integral_of_measurable hs hpos hγ
  filter_upwards [hpos] with n hn
  have h : Continuous (fun u => (amp (s n) u * phase (s n) γ u).re) :=
    Complex.continuous_re.comp ((continuous_amp hn).mul (continuous_phase _ _))
  exact (h.measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const).aestronglyMeasurable


noncomputable def gamma : ℝ := 13 * Real.pi^2 / 24

noncomputable def lambda : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi)^3)

theorem gamma_pos : 0 < gamma := by unfold gamma; positivity [Real.pi_pos]

theorem lambda_pos : 0 < lambda := by unfold lambda; positivity [Real.pi_pos]

noncomputable def centralScale (s : ℝ) : ℝ :=
  lambda * s^3 * Real.exp (gamma / s^2)

theorem centralScale_pos {s : ℝ} (hs : 0 < s) : 0 < centralScale s := by
  unfold centralScale
  positivity [lambda_pos]

private theorem sqrt_scale_line {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Complex.sqrt (point s u) = (s : ℂ) * Complex.sqrt (shape s u) := by
  have hshape : shape s u ≠ 0 := by
    intro hz
    have hh := shape_re s u
    rw [hz, Complex.zero_re] at hh
    norm_num at hh
  have hp : point s u = ((s^2 : ℝ) : ℂ) * shape s u := by
    unfold point shape
    push_cast
    ring
  have hs₂ : (0 : ℝ) < s^2 := pow_pos hs _
  have hs₂n : ((s^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs₂.ne'
  have he (z : ℂ) (hz : z ≠ 0) :
      Complex.sqrt z = Complex.exp (Complex.log z * (1/2)) := by
    unfold Complex.sqrt
    rw [Complex.cpow_def_of_ne_zero hz]
    congr 1
    ring
  have hsqrt : Complex.sqrt ((s^2 : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.sqrt_of_nonneg (by exact_mod_cast hs₂.le)]
    norm_cast
    simp [Real.sqrt_sq hs.le]
  rw [hp, ← hsqrt, he _ (mul_ne_zero hs₂n hshape), he _ hs₂n, he _ hshape,
    Complex.log_ofReal_mul hs₂ hshape, add_mul, Complex.exp_add, Complex.ofReal_log hs₂.le]

private theorem bLeading_formula {s : ℝ} (hs : 0 < s) (u : ℝ) :
    bLeading (point s u) = ((lambda * s^3 : ℝ) : ℂ)
      * Complex.sqrt (shape s u)^3 * Complex.exp ((gamma : ℂ) / point s u) := by
  unfold bLeading lambda gamma
  rw [sqrt_scale_line hs, mul_pow]
  have hc : Complex.sqrt (2 * (Real.pi : ℂ)) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.sqrt_of_nonneg (by exact_mod_cast (by positivity [Real.pi_pos] : 0 ≤ 2 * Real.pi))
  rw [hc]
  push_cast
  simp only [one_div]
  congr 1
  · ring
  · congr 1
    rw [div_div]

theorem central_integrand_identity {s : ℝ} (hs : 0 < s) (u : ℝ) :
    amp s u * phase s gamma u =
      bAtExp (point s u) *
        Complex.exp (-Complex.I * ((gamma : ℂ) / (s : ℂ)^4) * ((s : ℂ)^3 * u)) /
      (centralScale s : ℂ) := by
  have he := saddle_identity hs.ne' gamma u
  have hphase : phase s gamma u = Complex.exp (((gamma : ℂ) / point s u) -
      (gamma : ℂ) / (s : ℂ)^2 -
      Complex.I * ((gamma : ℂ) / (s : ℂ)^4) * ((s : ℂ)^3 * u)) := by
    unfold phase point
    rw [he]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hshape : Complex.sqrt (shape s u) ≠ 0 := by
    intro hz
    have hh := shape_sq s u
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hh
    have hh' := shape_re s u
    rw [← hh, Complex.zero_re] at hh'
    norm_num at hh'
  have hneg : -Complex.I * ((gamma : ℂ) / (s : ℂ)^4) * ((s : ℂ)^3 * u) =
      -(Complex.I * ((gamma : ℂ) / (s : ℂ)^4) * ((s : ℂ)^3 * u)) := by ring
  have hl : (lambda : ℂ) ≠ 0 := by exact_mod_cast lambda_pos.ne'
  unfold amp centralScale
  rw [hphase, bLeading_formula hs, Complex.exp_sub, Complex.exp_sub, hneg, Complex.exp_neg]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_div]
  field_simp [hs', hshape, hl, Complex.exp_ne_zero]


/-- An outer-arc exponential bound still vanishes after rescaling the arc. -/
theorem outer_error_tendsto {s : ℕ → ℝ} {c : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < s n) (hc : 0 < c) :
    Tendsto (fun n => Real.exp (-c / (s n)^2) / (s n)^3) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (s n)^2) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hs.pow 2, ?_⟩
    filter_upwards [hpos] with n hn
    exact pow_pos hn 2
  have hi := tendsto_inv_nhdsGT_zero.comp ht
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) c hc).comp hi
  apply he.congr'
  filter_upwards [hpos] with n hn
  have hpow : (((s n)^2)⁻¹) ^ (3/2 : ℝ) = ((s n)^3)⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast_mul (le_of_lt hn)]
    norm_num
  change ((s n)^2)⁻¹ ^ (3/2 : ℝ) * Real.exp (-c * ((s n)^2)⁻¹) = _
  rw [hpow]
  simp only [div_eq_mul_inv]
  ac_rfl


noncomputable def fourier (s θ : ℝ) : ℝ :=
  (bAtExp ((s : ℂ)^2 - Complex.I * (θ : ℂ)) *
    Complex.exp (-Complex.I * ((gamma : ℂ) / (s : ℂ)^4) * (θ : ℂ))).re

theorem central_change_variables {s : ℝ} (hs : 0 < s) :
    (∫ u, if |s*u| ≤ 1 then (amp s u * phase s gamma u).re else 0) =
      (∫ θ, if |θ| ≤ s^2 then fourier s θ else 0) / (s^3 * centralScale s) := by
  have hp (u : ℝ) : |s*u| ≤ 1 ↔ |s^3*u| ≤ s^2 := by
    have he : |s^3*u| = s^2 * |s*u| := by
      calc
        |s^3*u| = |s^2*(s*u)| := by congr 1; ring
        _ = s^2 * |s*u| := by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    rw [he]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ (b := |s*u|) (c := (1 : ℝ)) (pow_pos hs 2)).symm
  let g (θ : ℝ) := if |θ| ≤ s^2 then fourier s θ else 0
  have h (u : ℝ) : (if |s*u| ≤ 1 then (amp s u * phase s gamma u).re else 0) =
      g (s^3*u) / centralScale s := by
    unfold g
    by_cases hu : |s*u| ≤ 1
    · rw [if_pos hu, if_pos ((hp u).mp hu), central_integrand_identity hs, Complex.div_ofReal_re]
      unfold fourier point
      push_cast
      ring_nf
    · rw [if_neg hu, if_neg (mt (hp u).mpr hu), zero_div]
  simp_rw [h, div_eq_mul_inv]
  rw [integral_mul_const, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (pow_pos hs 3))]
  ring

theorem central_fourier_limit {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < s n) :
    Tendsto (fun n => (∫ θ, if |θ| ≤ (s n)^2 then fourier (s n) θ else 0) /
      ((s n)^3 * centralScale (s n))) atTop (𝓝 (Real.sqrt (Real.pi / gamma))) := by
  apply (central_eta_integral hs hpos gamma_pos).congr'
  filter_upwards [hpos] with n hn
  exact central_change_variables hn


theorem continuous_fourier {s : ℝ} (hs : 0 < s) :
    Continuous (fourier s) := by
  have hx : Continuous (fun θ : ℝ => bAtExp (point s (θ / s^3))) :=
    (continuous_b_on_line hs).comp (continuous_id.div_const _)
  have hp (θ : ℝ) : point s (θ/s^3) = (s : ℂ)^2 - Complex.I * (θ : ℂ) := by
    unfold point
    push_cast
    have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hn]
  simp_rw [hp] at hx
  apply Complex.continuous_re.comp
  exact hx.mul (by fun_prop)

theorem radial_norm_tendsto {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < s n) :
    Tendsto (fun n => ‖bAtExp ((s n)^2 : ℝ)‖ / centralScale (s n)) atTop (𝓝 1) := by
  have h := (amp_limit hs hpos 0).norm
  rw [norm_one] at h
  apply h.congr'
  filter_upwards [hpos] with n hn
  have hI := central_integrand_identity hn 0
  simp [point, phase] at hI
  rw [hI, norm_div, Complex.norm_real, Real.norm_of_nonneg (centralScale_pos hn).le]
  rw [Complex.ofReal_pow]

end LConvexSaddleAssembly

end

section

open Filter Topology MeasureTheory
open LConvexSaddleAssembly
open LConvexAnalytic

namespace LConvexSaddleCoefficient

noncomputable def radiusParam (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (gamma / (n : ℝ)))

theorem radiusParam_pos {n : ℕ} (hn : 0 < n) : 0 < radiusParam n := by
  unfold radiusParam
  positivity [gamma_pos]

theorem radiusParam_tendsto : Tendsto radiusParam atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((hi.const_mul gamma).sqrt).sqrt
  change Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (gamma / (n : ℝ)))) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_zero, Real.sqrt_zero] using h

theorem radiusParam_sq {n : ℕ} :
    (radiusParam n)^2 = Real.sqrt (gamma / (n : ℝ)) := by
  unfold radiusParam
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

theorem radiusParam_fourth {n : ℕ} :
    (radiusParam n)^4 = gamma / (n : ℝ) := by
  rw [show ∀ x : ℝ, x^4 = (x^2)^2 from fun x => by ring, radiusParam_sq]
  exact Real.sq_sqrt (div_nonneg gamma_pos.le (Nat.cast_nonneg _))

theorem saddle_index {n : ℕ} (hn : 0 < n) :
    gamma / (radiusParam n)^4 = (n : ℝ) := by
  rw [radiusParam_fourth]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp [gamma_pos.ne']

theorem b_fourier {n : ℕ} (hn : 0 < n) :
    (b n : ℝ) * Real.exp (-(n : ℝ) * (radiusParam n)^2) =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, LConvexSaddleAssembly.fourier (radiusParam n) θ := by
  have h := b_circle (pow_pos (radiusParam_pos hn) 2) n
  have hn' := congrArg Complex.ofReal (saddle_index hn)
  push_cast at hn'
  unfold LConvexSaddleAssembly.fourier
  rw [hn']
  have he (θ : ℝ) : (radiusParam n : ℂ)^2 - Complex.I * (θ : ℂ) =
      (((radiusParam n)^2 : ℝ) : ℂ) - (θ : ℂ) * Complex.I := by push_cast; ring
  have hf (θ : ℝ) : -Complex.I * (n : ℂ) * (θ : ℂ) = -(n : ℂ) * (θ : ℂ) * Complex.I := by ring
  simp_rw [he, hf]
  exact h


open scoped BigOperators

private noncomputable def onCircle (r x : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)

private theorem norm_onCircle {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    ‖onCircle r x‖ = r := by
  simp [onCircle, Complex.norm_exp, abs_of_nonneg hr]

private theorem onCircle_pow (r x : ℝ) (j : ℕ) :
    onCircle r x ^ j = (r^j : ℝ) * Complex.exp (((((j : ℝ) * x : ℝ) : ℂ)) * Complex.I) := by
  unfold onCircle
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

private noncomputable def eulerRatio (r x : ℝ) (j : ℕ) : ℝ :=
  (1-r^(j+1)) / ‖1 - onCircle r x ^ (j+1)‖

private theorem circle_factor_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x : ℝ) (j : ℕ) :
    ‖(1 + onCircle r x^(2*j+3)) / (1 - onCircle r x^(j+1))^3‖ /
      ‖(1 + (r : ℂ)^(2*j+3)) / (1 - (r : ℂ)^(j+1))^3‖ ≤ eulerRatio r x j := by
  let d := r^(j+1)
  let e := r^(2*j+3)
  let D := ‖1 - onCircle r x^(j+1)‖
  let E := ‖1 + onCircle r x^(2*j+3)‖
  have hd : 0 ≤ d := pow_nonneg hr _
  have hd1 : d < 1 := pow_lt_one₀ hr hr1 (by omega)
  have he : 0 ≤ e := pow_nonneg hr _
  have hD : 0 < D := by
    unfold D
    apply norm_pos_iff.mpr
    intro h
    have h' := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_pow, norm_onCircle hr] at h'
    exact (ne_of_lt hd1) h'.symm
  have hE : E ≤ 1 + e := by
    unfold E
    exact (norm_add_le _ _).trans_eq (by rw [norm_one, norm_pow, norm_onCircle hr])
  have hratio : (1-d)/D ≤ 1 := by
    change (1-r^(j+1))/‖1-onCircle r x^(j+1)‖ ≤ 1
    rw [onCircle_pow]
    apply (LConvex.outerArc_factor hd hd1 _).trans
    rw [Real.exp_le_one_iff]
    have hc := Real.cos_le_one (((j+1 : ℕ) : ℝ)*x)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd) (sub_nonneg.mpr hc)) (by norm_num)
  have hreal :
      ‖(1 + (r : ℂ)^(2*j+3)) / (1 - (r : ℂ)^(j+1))^3‖ =
        (1+e)/(1-d)^3 := by
    rw [show (1 + (r : ℂ)^(2*j+3)) / (1 - (r : ℂ)^(j+1))^3 =
      (((1+e)/(1-d)^3 : ℝ) : ℂ) by dsimp [d, e]; push_cast; rfl]
    rw [Complex.norm_real, Real.norm_of_nonneg]
    positivity
  rw [hreal, norm_div, norm_pow]
  change (E/D^3)/((1+e)/(1-d)^3) ≤ (1-d)/D
  have hratio' : 0 ≤ (1-d)/D := div_nonneg (sub_nonneg.mpr hd1.le) hD.le
  have hq : E / (1+e) ≤ 1 := (div_le_one (by positivity)).mpr hE
  have hEq : (E/D^3)/((1+e)/(1-d)^3) = (E/(1+e))*((1-d)/D)^3 := by
    have hd' : 1-d ≠ 0 := ne_of_gt (sub_pos.mpr hd1)
    have he' : 1+e ≠ 0 := by positivity
    field_simp [hd', he', hD.ne']
  rw [hEq]
  calc
    _ ≤ 1 * ((1-d)/D)^3 := mul_le_mul_of_nonneg_right hq (pow_nonneg hratio' 3)
    _ ≤ (1-d)/D := by
      rw [one_mul]
      nlinarith [mul_nonneg hratio' (mul_nonneg (sub_nonneg.mpr hratio)
        (add_nonneg hratio' zero_le_one))]

theorem positiveProduct_outer {r t x : ℝ} (hrt : 1-r ≤ t) (hr : (1/2 : ℝ) ≤ r)
    (hr1 : r < 1) (ht : 0 < t) (htx : t ≤ |x|) (hx : |x| ≤ Real.pi) :
    ‖positiveProduct (onCircle r x)‖ / ‖positiveProduct (r : ℂ)‖ ≤
      Real.exp (-(1 / ((Real.pi^2+4)*t)) / 4) := by
  have hr0 : 0 ≤ r := by linarith
  have hQ : ‖onCircle r x‖ < 1 := by rwa [norm_onCircle hr0]
  have hR : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have hPn : ‖positiveProduct (r : ℂ)‖ ≠ 0 := by
    have h := one_le_positiveProduct_real hr0 hr1
    exact ne_of_gt (zero_lt_one.trans_le (h.trans (Complex.re_le_norm _)))
  have hp := (tendsto_positiveProduct hQ).norm.div (tendsto_positiveProduct hR).norm hPn
  have heuler {q : ℂ} (hq : ‖q‖ < 1) :
      Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, (1-q^(j+1))) atTop (𝓝 (eulerProduct q)) :=
    (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  have heN : ‖eulerProduct (onCircle r x)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    simp only [eulerProduct, sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro j hj
      have hz : onCircle r x^(j+1) = 1 := by linear_combination -hj
      have h := congrArg norm hz
      rw [norm_pow, norm_one, norm_onCircle hr0] at h
      exact (ne_of_lt (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j))) h
    · simpa using (summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg _) hQ)
  have he := (heuler hR).norm.div (heuler hQ).norm heN
  have hE : Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, eulerRatio r x j) atTop
      (𝓝 (‖eulerProduct (r : ℂ)‖ / ‖eulerProduct (onCircle r x)‖)) := by
    apply he.congr
    intro N
    simp only [eulerRatio, norm_prod, Finset.prod_div_distrib, Pi.div_apply]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [show (1 - (r : ℂ)^(j+1)) = (((1-r^(j+1)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))]
  have hcomp := le_of_tendsto_of_tendsto' hp hE (fun N => by
    simp only [norm_prod, Pi.div_apply, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (fun j _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
    intro j _
    exact circle_factor_bound hr0 hr1 x j)
  refine hcomp.trans (LConvex.outerArc_limit hrt hr hr1 ht htx hx ?_)
  apply hE.congr
  intro N
  simp only [eulerRatio, onCircle_pow]


private noncomputable def outerC : ℝ := 1 / (4*(Real.pi^2+4))

private theorem outerC_pos : 0 < outerC := by unfold outerC; positivity

private theorem exp_onCircle (t x : ℝ) :
    onCircle (Real.exp (-t)) x = Complex.exp (-((t : ℂ) - Complex.I * (x : ℂ))) := by
  unfold onCircle
  rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1
  ring

private theorem b_outer {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2)
    (htx : t ≤ |x|) (hx : |x| ≤ Real.pi) :
    ‖bAtExp ((t : ℂ) - Complex.I * (x : ℂ))‖ ≤
      ‖bAtExp (t : ℂ)‖ * Real.exp (-outerC/t) := by
  have hr := Real.add_one_le_exp (-t)
  have h := positiveProduct_outer (r := Real.exp (-t)) (by linarith)
    (by linarith) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)) ht htx hx
  rw [exp_onCircle, positiveProduct_exp (by simpa [Complex.mul_re] using ht),
    Complex.ofReal_exp, Complex.ofReal_neg, positiveProduct_exp (by simpa using ht)] at h
  have hB : 0 < ‖bAtExp (t : ℂ)‖ :=
    (bAtExp_real_pos ht).trans_le (Complex.re_le_norm _)
  apply (div_le_iff₀ hB).mp at h
  have hc : -(1 / ((Real.pi^2+4)*t)) / 4 = -outerC/t := by
    unfold outerC
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hc] at h
  simpa only [mul_comm] using h

private noncomputable def cut (s θ : ℝ) : ℝ :=
  if |θ| ≤ s^2 then LConvexSaddleAssembly.fourier s θ else 0

private noncomputable def remainder (s θ : ℝ) : ℝ :=
  if |θ| ≤ s^2 then 0 else LConvexSaddleAssembly.fourier s θ

private theorem abs_fourier_le {s θ : ℝ} (hs : 0 < s) (hs2 : s^2 ≤ 1/2)
    (hθ : s^2 ≤ |θ|) (hπ : |θ| ≤ Real.pi) :
    |LConvexSaddleAssembly.fourier s θ| ≤
      ‖bAtExp (s^2 : ℝ)‖ * Real.exp (-outerC/s^2) := by
  unfold LConvexSaddleAssembly.fourier
  have he : ‖Complex.exp (-Complex.I * ((gamma : ℂ) / (s : ℂ)^4) * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hx : (gamma : ℂ) / (s : ℂ)^4 = ((gamma / s^4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hx]
    simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_div, -Complex.ofReal_pow]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, he, mul_one]
  exact_mod_cast b_outer (pow_pos hs 2) hs2 hθ hπ

private theorem remainder_bound {s : ℝ} (hs : 0 < s) (hs2 : s^2 ≤ 1/2) :
    |∫ θ in -Real.pi..Real.pi, remainder s θ| ≤
      (‖bAtExp (s^2 : ℝ)‖ * Real.exp (-outerC/s^2)) * (2*Real.pi) := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := remainder s)
    (a := -Real.pi) (b := Real.pi) (C := ‖bAtExp (s^2 : ℝ)‖ * Real.exp (-outerC/s^2))
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  apply (h ?_).trans_eq
  · simp [abs_of_nonneg (show 0 ≤ Real.pi + Real.pi by positivity [Real.pi_pos]), two_mul]
  · intro θ hθ
    rw [Set.uIoc_of_le hπ] at hθ
    rw [Real.norm_eq_abs]
    unfold remainder
    split_ifs with hc
    · rw [abs_zero]
      positivity
    · exact abs_fourier_le hs hs2 (le_of_not_ge hc)
        (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)


private theorem tail_tendsto {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < s n) :
    Tendsto (fun n => (∫ θ in -Real.pi..Real.pi, remainder (s n) θ) /
      ((s n)^3 * centralScale (s n))) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun n => (s n)^2) atTop (𝓝 0) := by simpa using hs.pow 2
  have hbound := ((radial_norm_tendsto hs hpos).mul
    (outer_error_tendsto hs hpos outerC_pos)).const_mul (2*Real.pi)
  have hB : Tendsto (fun n => (2*Real.pi) * (‖bAtExp ((s n)^2 : ℝ)‖ / centralScale (s n) *
      (Real.exp (-outerC/(s n)^2) / (s n)^3))) atTop (𝓝 0) := by simpa using hbound
  apply squeeze_zero_norm' _ hB
  filter_upwards [hpos, hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with n hn hN
  have hD : 0 < (s n)^3 * centralScale (s n) := mul_pos (pow_pos hn 3) (centralScale_pos hn)
  rw [norm_div, Real.norm_of_nonneg hD.le, Real.norm_eq_abs]
  have hm := div_le_div_of_nonneg_right (remainder_bound hn hN) hD.le
  refine hm.trans_eq ?_
  simp only [Complex.ofReal_pow]
  ring

private theorem integral_split {s : ℝ} (hs : 0 < s) (hsmall : s^2 < Real.pi) :
    (∫ θ in -Real.pi..Real.pi, LConvexSaddleAssembly.fourier s θ) =
      (∫ θ, cut s θ) + (∫ θ in -Real.pi..Real.pi, remainder s θ) := by
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let A := Set.Ioc (-Real.pi) Real.pi
  let M := volume.restrict A
  have hA : Integrable (LConvexSaddleAssembly.fourier s) M :=
    (continuous_fourier hs).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hC : MeasurableSet {θ : ℝ | |θ| ≤ s^2} :=
    measurableSet_le (by fun_prop) measurable_const
  have hcut : Integrable (cut s) M := by
    have he : cut s = Set.indicator {θ : ℝ | |θ| ≤ s^2} (LConvexSaddleAssembly.fourier s) := by
      funext θ
      simp only [cut, Set.indicator, Set.mem_ofPred_eq]
    rw [he]
    exact hA.indicator hC
  have hrem : Integrable (remainder s) M := by
    have he : remainder s = LConvexSaddleAssembly.fourier s - cut s := by
      funext θ
      by_cases h : |θ| ≤ s^2
      · simp only [remainder, cut, Pi.sub_apply, if_pos h, sub_self]
      · simp only [remainder, cut, Pi.sub_apply, if_neg h, sub_zero]
    rw [he]
    exact hA.sub hcut
  have hm : (∫ θ, cut s θ ∂M) = ∫ θ, cut s θ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro θ hθ
    unfold cut
    apply if_neg
    intro hc
    exact hθ ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩
  simp_rw [intervalIntegral.integral_of_le hp]
  change (∫ θ, LConvexSaddleAssembly.fourier s θ ∂M) = _
  rw [← hm, ← integral_add hcut hrem]
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  by_cases h : |θ| ≤ s^2
  · simp [cut, remainder, h]
  · simp [cut, remainder, h]

theorem full_fourier_limit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < s n) :
    Tendsto (fun n => (∫ θ in -Real.pi..Real.pi, LConvexSaddleAssembly.fourier (s n) θ) /
      ((s n)^3 * centralScale (s n))) atTop (𝓝 (Real.sqrt (Real.pi / gamma))) := by
  have h := (central_fourier_limit hs hpos).add (tail_tendsto hs hpos)
  rw [add_zero] at h
  apply h.congr'
  have hsmall : Tendsto (fun n => (s n)^2) atTop (𝓝 0) := by simpa using hs.pow 2
  filter_upwards [hpos, hsmall.eventually_lt_const Real.pi_pos] with n hn hN
  rw [integral_split hn hN, add_div]
  rfl


private theorem gamma_sqrt_factor : 2 * Real.sqrt gamma =
    Real.pi * Real.sqrt (13/6) := by
  apply (sq_eq_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt gamma)
    (by positivity [Real.pi_pos] : 0 ≤ Real.pi * Real.sqrt (13/6))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt gamma_pos.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13/6)]
  unfold gamma
  ring

private theorem coefficient_constant :
    lambda * gamma / (2 * Real.sqrt Real.pi) = 13 * Real.sqrt 2 / 384 := by
  have hπ := Real.pi_pos
  have hp := Real.sqrt_pos.mpr hπ
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h2sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpsq := Real.sq_sqrt hπ.le
  have hpc : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show ∀ x : ℝ, x^4 = (x^2)^2 from fun x => by ring, hpsq]
  have h2c : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2sq]
  calc
    _ = (13/24) * Real.pi^2 / (4*(Real.sqrt 2)^3*(Real.sqrt Real.pi)^4) := by
      unfold lambda gamma
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [mul_pow, div_eq_mul_inv, mul_inv]
      ring
    _ = 13 * Real.sqrt 2 / 384 := by
      rw [hpc, h2c]
      field_simp [hπ.ne', h2.ne']
      nlinarith [mul_eq_mul_left_iff.mp (show Real.pi^2 * (Real.sqrt 2)^2 = Real.pi^2 * 2 by rw [h2sq])]

private theorem saddle_phase {n : ℕ} (hn : 0 < n) :
    gamma / (radiusParam n)^2 + (n : ℝ) * (radiusParam n)^2 =
      (Real.pi * Real.sqrt (13/6)) * Real.sqrt (n : ℝ) := by
  have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs := radiusParam_pos hn
  have ht : gamma / (radiusParam n)^2 = (n : ℝ) * (radiusParam n)^2 := by
    apply (div_eq_iff (pow_ne_zero 2 hs.ne')).2
    rw [mul_assoc, ← pow_add, show (2+2 : ℕ) = 4 from rfl, radiusParam_fourth]
    exact (mul_div_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn))).symm
  have hver : (n : ℝ) * (radiusParam n)^2 = Real.sqrt gamma * Real.sqrt (n : ℝ) := by
    rw [radiusParam_sq, Real.sqrt_div gamma_pos.le]
    field_simp [hp.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  rw [ht, hver, ← gamma_sqrt_factor]
  ring

private theorem radial_power (n : ℕ) :
    (radiusParam n)^6 = gamma * Real.sqrt gamma * (n : ℝ)^(-(3:ℝ)/2) := by
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hg : (Real.sqrt gamma)^3 = gamma * Real.sqrt gamma := by
    rw [pow_succ, Real.sq_sqrt gamma_pos.le]
  have he : (n : ℝ)^(-(3:ℝ)/2) = ((Real.sqrt (n : ℝ))^3)⁻¹ := by
    rw [Real.sqrt_eq_rpow, show -(3:ℝ)/2 = -((1/2)*(3:ℝ)) by ring,
      Real.rpow_neg hn', Real.rpow_mul hn',
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show ∀ x : ℝ, x^6 = (x^2)^3 from fun x => by ring,
    radiusParam_sq, Real.sqrt_div gamma_pos.le, div_pow, hg, he, div_eq_mul_inv]


private theorem mass_pos : 0 < Real.sqrt (Real.pi/gamma) :=
  Real.sqrt_pos.mpr (div_pos Real.pi_pos gamma_pos)

private theorem saddle_scale_formula {n : ℕ} (hn : 0 < n) :
    ((radiusParam n)^3 * centralScale (radiusParam n) * Real.sqrt (Real.pi / gamma)) *
      (2 * Real.pi)⁻¹ * Real.exp ((n : ℝ) * (radiusParam n)^2) =
      model (13 * Real.sqrt 2 / 384) (-(3:ℝ)/2) (Real.pi * Real.sqrt (13/6)) n := by
  let s := radiusParam n
  have hg : 0 < Real.sqrt gamma := Real.sqrt_pos.mpr gamma_pos
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi : Real.sqrt Real.pi / (2 * Real.pi) = (2 * Real.sqrt Real.pi)⁻¹ := by
    field_simp [hp.ne', Real.pi_ne_zero]
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hpow : s^6 / Real.sqrt gamma = gamma * (n : ℝ)^(-(3 : ℝ)/2) := by
    rw [show s^6 = (radiusParam n)^6 from rfl, radial_power n]
    field_simp [hg.ne']
  unfold centralScale model
  rw [Real.sqrt_div Real.pi_pos.le, ← saddle_phase hn, Real.exp_add]
  change s^3 * (lambda * s^3 * Real.exp (gamma/s^2)) *
      (Real.sqrt Real.pi / Real.sqrt gamma) * (2*Real.pi)⁻¹ *
      Real.exp ((n : ℝ)*s^2) = _
  calc
    _ = lambda * (s^6 / Real.sqrt gamma) * (Real.sqrt Real.pi / (2*Real.pi)) *
        (Real.exp (gamma/s^2) * Real.exp ((n : ℝ)*s^2)) := by ring
    _ = _ := by
      rw [hpow, hpi, ← coefficient_constant]
      ring

/-- The comparison product has the full coefficient asymptotic with its exact constant. -/
theorem b_model_limit :
    Tendsto (fun n : ℕ => (b n : ℝ) /
      model (13*Real.sqrt 2/384) (-(3:ℝ)/2) (Real.pi*Real.sqrt (13/6)) n) atTop (𝓝 1) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < radiusParam n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact radiusParam_pos hn
  have h := (full_fourier_limit radiusParam_tendsto hpos).div_const (Real.sqrt (Real.pi/gamma))
  rw [div_self mass_pos.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let s := radiusParam n
  let I := ∫ θ in -Real.pi..Real.pi, LConvexSaddleAssembly.fourier s θ
  have hD : s^3 * centralScale s ≠ 0 :=
    (mul_pos (pow_pos (radiusParam_pos hn) 3) (centralScale_pos (radiusParam_pos hn))).ne'
  have hp : (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos]
  have hb : (b n : ℝ) = (2*Real.pi)⁻¹ * I * Real.exp ((n : ℝ)*s^2) := by
    have hf := b_fourier hn
    change (b n : ℝ) * Real.exp (-(n : ℝ)*s^2) = (2*Real.pi)⁻¹ * I at hf
    rw [neg_mul, Real.exp_neg] at hf
    apply (div_eq_iff (ne_of_gt (Real.exp_pos ((n : ℝ)*s^2)))).mp
    simpa only [div_eq_mul_inv] using hf
  change I / (s^3 * centralScale s) / Real.sqrt (Real.pi/gamma) = _
  rw [← saddle_scale_formula hn, hb]
  change _ = ((2*Real.pi)⁻¹*I*Real.exp ((n : ℝ)*s^2)) /
    ((s^3* centralScale s * Real.sqrt (Real.pi/gamma))*(2*Real.pi)⁻¹*Real.exp ((n : ℝ)*s^2))
  field_simp [hD, mass_pos.ne', hp, ne_of_gt (Real.exp_pos _)]


end LConvexSaddleCoefficient

end

section

open OMA.S_oeis_a126764

/-- The row decomposition gives the area recurrence for the canonical geometric count. -/
theorem LConvexWidth.area_count (n : ℕ) : (a n : ℤ) = areaSeriesCoeff n :=
  LConvexWidth.geometric_count widthCount
    (LConvexWidth.peel_of_equiv LConvexWidth.widthProfile_finite
      LConvexWidth.widthProfile_area_lower widthProfilePeelEquiv)
    LConvexWidth.widthCount_total n

theorem OMA.solution : type_of% @OMA.S_oeis_a126764.main := by
  apply LConvexTransfer.area_asymptotic LConvexWidth.area_count
  exact LConvexSaddleCoefficient.b_model_limit

end
