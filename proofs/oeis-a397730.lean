import OMAStatements.S_oeis_a397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

theorem mem_up {i j : ℕ} {v : ℕ × ℕ} :
    v ∈ up i j ↔ v = (i, j) ∨ v = (i + 1, j) ∨ v = (i, j + 1) := by
  simp [up]

theorem mem_down {i j : ℕ} {v : ℕ × ℕ} :
    v ∈ down i j ↔ v = (i + 1, j) ∨ v = (i, j + 1) ∨ v = (i + 1, j + 1) := by
  simp [down]

theorem up_inj {i j a b : ℕ} (h : up i j = up a b) : i = a ∧ j = b := by
  have h1 : (i, j) ∈ up a b := by rw [← h]; exact mem_up.2 (Or.inl rfl)
  have h2 : (a, b) ∈ up i j := by rw [h]; exact mem_up.2 (Or.inl rfl)
  simp only [mem_up, Prod.mk.injEq] at h1 h2
  omega

theorem down_inj {i j a b : ℕ} (h : down i j = down a b) : i = a ∧ j = b := by
  have h1 : (i + 1, j + 1) ∈ down a b := by rw [← h]; exact mem_down.2 (Or.inr (Or.inr rfl))
  have h2 : (a + 1, b + 1) ∈ down i j := by rw [h]; exact mem_down.2 (Or.inr (Or.inr rfl))
  simp only [mem_down, Prod.mk.injEq] at h1 h2
  omega

theorem up_inj_iff {i j a b : ℕ} : up i j = up a b ↔ i = a ∧ j = b :=
  ⟨up_inj, fun h => by rw [h.1, h.2]⟩

theorem down_inj_iff {i j a b : ℕ} : down i j = down a b ↔ i = a ∧ j = b :=
  ⟨down_inj, fun h => by rw [h.1, h.2]⟩

theorem up_ne_down (i j a b : ℕ) : up i j ≠ down a b := by
  intro h
  have h1 : (i, j) ∈ down a b := by rw [← h]; exact mem_up.2 (Or.inl rfl)
  have h2 : (a + 1, b) ∈ up i j := by rw [h]; exact mem_down.2 (Or.inl rfl)
  have h3 : (a, b + 1) ∈ up i j := by rw [h]; exact mem_down.2 (Or.inr (Or.inl rfl))
  simp only [mem_up, mem_down, Prod.mk.injEq] at h1 h2 h3
  omega

theorem up_up {i j a b : ℕ} (hne : up i j ≠ up a b) : (up i j ∩ up a b).card < 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < (up i j ∩ up a b).card)
  rw [mem_inter] at hx hy
  apply hne
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hx1 := hx.1
  have hx2 := hx.2
  have hy1 := hy.1
  have hy2 := hy.2
  simp only [mem_up, Prod.mk.injEq] at hx1 hx2 hy1 hy2
  simp only [ne_eq, Prod.mk.injEq] at hxy
  have : i = a ∧ j = b := by omega
  rw [this.1, this.2]

theorem down_down {i j a b : ℕ} (hne : down i j ≠ down a b) : (down i j ∩ down a b).card < 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < (down i j ∩ down a b).card)
  rw [mem_inter] at hx hy
  apply hne
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hx1 := hx.1
  have hx2 := hx.2
  have hy1 := hy.1
  have hy2 := hy.2
  simp only [mem_down, Prod.mk.injEq] at hx1 hx2 hy1 hy2
  simp only [ne_eq, Prod.mk.injEq] at hxy
  have : i = a ∧ j = b := by omega
  rw [this.1, this.2]

theorem ud_iff {a b i j : ℕ} : (up a b ∩ down i j).card < 2 ↔
    ¬((a = i ∧ b = j) ∨ (a = i + 1 ∧ b = j) ∨ (a = i ∧ b = j + 1)) := by
  constructor
  · intro hc hcase
    have key : 1 < (up a b ∩ down i j).card := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine one_lt_card.2 ⟨(a + 1, b), ?_, (a, b + 1), ?_, ?_⟩ <;>
          simp only [mem_inter, mem_up, mem_down, ne_eq, Prod.mk.injEq, and_true, true_and, true_or, or_true] <;> omega
      · refine one_lt_card.2 ⟨(a, b), ?_, (a, b + 1), ?_, ?_⟩ <;>
          simp only [mem_inter, mem_up, mem_down, ne_eq, Prod.mk.injEq, and_true, true_and, true_or, or_true] <;> omega
      · refine one_lt_card.2 ⟨(a, b), ?_, (a + 1, b), ?_, ?_⟩ <;>
          simp only [mem_inter, mem_up, mem_down, ne_eq, Prod.mk.injEq, and_true, true_and, true_or, or_true] <;> omega
    omega
  · intro hn
    by_contra hc
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < (up a b ∩ down i j).card)
    rw [mem_inter] at hx hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    have hx1 := hx.1
    have hx2 := hx.2
    have hy1 := hy.1
    have hy2 := hy.2
    simp only [mem_up, mem_down, Prod.mk.injEq] at hx1 hx2 hy1 hy2
    simp only [ne_eq, Prod.mk.injEq] at hxy
    omega

theorem rot_up {n i j : ℕ} (h : i + j < n) : (up i j).image (rot n) = up j (n - 1 - i - j) := by
  ext ⟨x, y⟩
  simp only [up, rot, image_insert, image_singleton, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor <;> intro h' <;> omega

theorem rot_down {n i j : ℕ} (h : i + j + 1 < n) :
    (down i j).image (rot n) = down j (n - 2 - i - j) := by
  ext ⟨x, y⟩
  simp only [down, rot, image_insert, image_singleton, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor <;> intro h' <;> omega

theorem rot3 {n : ℕ} {v : ℕ × ℕ} (h : v.1 + v.2 ≤ n) : rot n (rot n (rot n v)) = v := by
  obtain ⟨x, y⟩ := v
  simp only [rot, Prod.mk.injEq] at h ⊢
  omega

theorem mem_cells {n : ℕ} {t : Finset (ℕ × ℕ)} :
    t ∈ cells n ↔ (∃ i j, i + j < n ∧ up i j = t) ∨ (∃ i j, i + j + 1 < n ∧ down i j = t) := by
  simp only [cells, mem_union, mem_image, mem_filter, mem_product, mem_range, Prod.exists]
  constructor
  · rintro (⟨i, j, ⟨-, h⟩, e⟩ | ⟨i, j, ⟨-, h⟩, e⟩)
    · exact Or.inl ⟨i, j, h, e⟩
    · exact Or.inr ⟨i, j, h, e⟩
  · rintro (⟨i, j, h, e⟩ | ⟨i, j, h, e⟩)
    · exact Or.inl ⟨i, j, ⟨⟨by omega, by omega⟩, h⟩, e⟩
    · exact Or.inr ⟨i, j, ⟨⟨by omega, by omega⟩, h⟩, e⟩

theorem cell_bound {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ cells n) {v : ℕ × ℕ} (hv : v ∈ t) :
    v.1 + v.2 ≤ n := by
  rcases mem_cells.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · rcases mem_up.1 hv with rfl | rfl | rfl <;> dsimp only <;> omega
  · rcases mem_down.1 hv with rfl | rfl | rfl <;> dsimp only <;> omega

theorem rot_mem {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ cells n) : t.image (rot n) ∈ cells n := by
  rcases mem_cells.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · rw [rot_up h]; exact mem_cells.2 (Or.inl ⟨j, n - 1 - i - j, by omega, rfl⟩)
  · rw [rot_down h]; exact mem_cells.2 (Or.inr ⟨j, n - 2 - i - j, by omega, rfl⟩)

theorem rot3_cell {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ cells n) :
    ((t.image (rot n)).image (rot n)).image (rot n) = t := by
  rw [image_image, image_image]
  conv_rhs => rw [← image_id (s := t)]
  apply image_congr
  intro v hv
  simp only [Function.comp, id]
  exact rot3 (cell_bound ht (mem_coe.1 hv))

theorem g_inj {n : ℕ} {s t : Finset (ℕ × ℕ)} (hs : s ∈ cells n) (ht : t ∈ cells n)
    (h : s.image (rot n) = t.image (rot n)) : s = t := by
  rw [← rot3_cell hs, ← rot3_cell ht, h]

theorem rot_injOn {n : ℕ} {s t : Finset (ℕ × ℕ)} (hs : s ∈ cells n) (ht : t ∈ cells n) :
    Set.InjOn (rot n) ((s : Set (ℕ × ℕ)) ∪ (t : Set (ℕ × ℕ))) := by
  intro v hv w hw hvw
  have bv : v.1 + v.2 ≤ n := by
    rcases hv with hv | hv
    · exact cell_bound hs (mem_coe.1 hv)
    · exact cell_bound ht (mem_coe.1 hv)
  have bw : w.1 + w.2 ≤ n := by
    rcases hw with hw | hw
    · exact cell_bound hs (mem_coe.1 hw)
    · exact cell_bound ht (mem_coe.1 hw)
  rw [← rot3 bv, ← rot3 bw, hvw]

theorem mem_triples {n : ℕ} {X : Finset (Finset (ℕ × ℕ))} :
    X ∈ triples n ↔ X ⊆ cells n ∧ X.card = 3 ∧ NoCommonSide X := by
  simp only [triples, mem_filter, mem_powersetCard, and_assoc]

theorem rotSet_mem {n : ℕ} {X : Finset (Finset (ℕ × ℕ))} (hX : X ∈ triples n) :
    rotSet n X ∈ triples n := by
  rw [mem_triples] at hX ⊢
  obtain ⟨hsub, hcard, hncs⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    exact rot_mem (hsub hs)
  · rw [rotSet, card_image_of_injOn]
    · exact hcard
    · intro s hs t ht hst
      exact g_inj (hsub hs) (hsub ht) hst
  · intro s' hs' t' ht' hne
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    have hst : s ≠ t := fun h => hne (by rw [h])
    rw [← image_inter_of_injOn s t (rot_injOn (hsub hs) (hsub ht))]
    exact lt_of_le_of_lt card_image_le (hncs s hs t ht hst)

theorem rotSet3 {n : ℕ} {X : Finset (Finset (ℕ × ℕ))} (hX : X ⊆ cells n) :
    rotSet n (rotSet n (rotSet n X)) = X := by
  simp only [rotSet, image_image]
  conv_rhs => rw [← image_id (s := X)]
  apply image_congr
  intro t ht
  simp only [Function.comp, id]
  exact rot3_cell (hX (mem_coe.1 ht))

/-! ## Orbits of a map of order dividing 3 -/

theorem card_orb3 {α : Type*} [DecidableEq α] (f : α → α) (x : α) (h3 : f (f (f x)) = x)
    (hx : f x ≠ x) : ({x, f x, f (f x)} : Finset α).card = 3 := by
  have h1 : f (f x) ≠ x := by
    intro h; apply hx
    have := congrArg f h
    rw [h3] at this; exact this.symm
  have h2 : f (f x) ≠ f x := by
    intro h; apply hx
    have := congrArg f h
    rw [h3, h] at this; exact this.symm
  rw [card_eq_three]
  exact ⟨x, f x, f (f x), Ne.symm hx, Ne.symm h1, Ne.symm h2, rfl⟩

theorem orb_lemma {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hS : ∀ x ∈ S, f x ∈ S) (h3 : ∀ x ∈ S, f (f (f x)) = x) :
    S.card = (S.filter (fun x => f x = x)).card +
        3 * ((S.image (fun x => ({x, f x, f (f x)} : Finset α))).filter
          (fun Y => Y.card = 3)).card ∧
    (S.image (fun x => ({x, f x, f (f x)} : Finset α))).card =
      (S.filter (fun x => f x = x)).card +
        ((S.image (fun x => ({x, f x, f (f x)} : Finset α))).filter (fun Y => Y.card = 3)).card := by
  set o : α → Finset α := fun x => {x, f x, f (f x)} with ho
  have mem_o : ∀ x ∈ S, ∀ z ∈ o x, z ∈ S := by
    intro x hx z hz
    simp only [ho, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hS _ hx
    · exact hS _ (hS _ hx)
  have o_eq : ∀ x ∈ S, ∀ z ∈ o x, o z = o x := by
    intro x hx z hz
    simp only [ho, mem_insert, mem_singleton] at hz
    have h4 : f (f (f (f x))) = f x := by rw [h3 x hx]
    rcases hz with rfl | rfl | rfl
    · rfl
    · simp only [ho, h3 _ hx]
      ext w; simp only [mem_insert, mem_singleton]; tauto
    · simp only [ho, h3 x hx, h4]
      ext w; simp only [mem_insert, mem_singleton]; tauto
  have self_o : ∀ z, z ∈ o z := by intro z; simp [ho]
  have fix_o : ∀ x, f x = x → o x = {x} := by intro x hx; simp [ho, hx]
  have fib : ∀ x ∈ S, S.filter (fun z => o z = o x) = o x := by
    intro x hx
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨-, hz⟩; rw [← hz]; exact self_o z
    · intro hz; exact ⟨mem_o x hx z hz, o_eq x hx z hz⟩
  have h1 : S.card = ∑ Y ∈ S.image o, (S.filter (fun z => o z = Y)).card :=
    card_eq_sum_card_image o S
  have h2 : (S.filter (fun x => f x = x)).card =
      ∑ Y ∈ S.image o, ((S.filter (fun x => f x = x)).filter (fun z => o z = Y)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem o (mem_filter.1 hx).1)
  have h3' : ((S.image o).filter (fun Y => Y.card = 3)).card =
      ∑ Y ∈ S.image o, if Y.card = 3 then 1 else 0 := card_filter _ _
  have hI : (S.image o).card = ∑ Y ∈ S.image o, 1 := by simp
  have key : ∀ Y ∈ S.image o, (S.filter (fun z => o z = Y)).card =
      ((S.filter (fun x => f x = x)).filter (fun z => o z = Y)).card +
        3 * (if Y.card = 3 then 1 else 0) ∧
      1 = ((S.filter (fun x => f x = x)).filter (fun z => o z = Y)).card +
        (if Y.card = 3 then 1 else 0) := by
    intro Y hY
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hY
    rw [fib x hx]
    by_cases hfx : f x = x
    · have e : (S.filter (fun x => f x = x)).filter (fun z => o z = o x) = {x} := by
        ext z
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨-, hfz⟩, hoz⟩
          rw [fix_o z hfz, fix_o x hfx] at hoz
          exact singleton_injective hoz
        · rintro rfl; exact ⟨⟨hx, hfx⟩, rfl⟩
      rw [e, fix_o x hfx]; simp
    · have h3x : (o x).card = 3 := card_orb3 f x (h3 x hx) hfx
      have e : (S.filter (fun x => f x = x)).filter (fun z => o z = o x) = ∅ := by
        ext z
        simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨⟨-, hfz⟩, hoz⟩
        rw [← hoz, fix_o z hfz] at h3x
        simp at h3x
      rw [e, h3x]; simp
  constructor
  · rw [h1, h2, h3', mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun Y hY => (key Y hY).1)
  · rw [hI, h2, h3', ← sum_add_distrib]
    exact sum_congr rfl (fun Y hY => (key Y hY).2)

end OMA.P397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

/-! ## Fixed cells and fixed triples -/

theorem fix_cells (n : ℕ) :
    ((cells n).filter (fun t => t.image (rot n) = t)).card = if n % 3 = 0 then 0 else 1 := by
  have key : ∀ t, t ∈ (cells n).filter (fun t => t.image (rot n) = t) ↔
      (n % 3 = 1 ∧ t = up (n / 3) (n / 3)) ∨ (n % 3 = 2 ∧ t = down (n / 3) (n / 3)) := by
    intro t
    rw [mem_filter, mem_cells]
    constructor
    · rintro ⟨⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩, hf⟩
      · rw [rot_up h] at hf
        obtain ⟨h1, h2⟩ := up_inj hf
        left
        refine ⟨by omega, ?_⟩
        rw [up_inj_iff]; omega
      · rw [rot_down h] at hf
        obtain ⟨h1, h2⟩ := down_inj hf
        right
        refine ⟨by omega, ?_⟩
        rw [down_inj_iff]; omega
    · rintro (⟨h3, rfl⟩ | ⟨h3, rfl⟩)
      · refine ⟨Or.inl ⟨n / 3, n / 3, by omega, rfl⟩, ?_⟩
        rw [rot_up (by omega), up_inj_iff]; omega
      · refine ⟨Or.inr ⟨n / 3, n / 3, by omega, rfl⟩, ?_⟩
        rw [rot_down (by omega), down_inj_iff]; omega
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · rw [if_pos h, card_eq_zero]
    ext t
    rw [key]
    simp only [notMem_empty, iff_false]
    rintro (⟨h', _⟩ | ⟨h', _⟩) <;> omega
  · rw [if_neg (by omega), card_eq_one]
    refine ⟨up (n / 3) (n / 3), ?_⟩
    ext t
    rw [key, mem_singleton]
    constructor
    · rintro (⟨_, h'⟩ | ⟨h', _⟩)
      · exact h'
      · omega
    · intro h'; exact Or.inl ⟨h, h'⟩
  · rw [if_neg (by omega), card_eq_one]
    refine ⟨down (n / 3) (n / 3), ?_⟩
    ext t
    rw [key, mem_singleton]
    constructor
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · omega
      · exact h'
    · intro h'; exact Or.inr ⟨h, h'⟩

theorem fixed_eq (n : ℕ) : (triples n).filter (fun X => rotSet n X = X) =
    ((cells n).image (fun t => ({t, t.image (rot n), (t.image (rot n)).image (rot n)} :
      Finset (Finset (ℕ × ℕ))))).filter (fun Y => Y.card = 3) := by
  ext X
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hX, hfix⟩
    obtain ⟨hsub, hcard, hncs⟩ := mem_triples.1 hX
    have hex : ∃ t ∈ X, t.image (rot n) ≠ t := by
      by_contra hno
      push_neg at hno
      have hs : X ⊆ (cells n).filter (fun t => t.image (rot n) = t) :=
        fun t ht => mem_filter.2 ⟨hsub ht, hno t ht⟩
      have h1 := card_le_card hs
      rw [fix_cells] at h1
      split_ifs at h1 <;> omega
    obtain ⟨t, ht, hgt⟩ := hex
    have hg : ∀ s ∈ X, s.image (rot n) ∈ X := by
      intro s hs; rw [← hfix]; exact mem_image_of_mem _ hs
    have hsubo : ({t, t.image (rot n), (t.image (rot n)).image (rot n)} :
        Finset (Finset (ℕ × ℕ))) ⊆ X := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ht
      · exact hg _ ht
      · exact hg _ (hg _ ht)
    have hc3 := card_orb3 (fun s : Finset (ℕ × ℕ) => s.image (rot n)) t
      (rot3_cell (hsub ht)) hgt
    have heq := eq_of_subset_of_card_le hsubo (by rw [hcard]; exact hc3.ge)
    refine ⟨⟨t, hsub ht, heq⟩, hcard⟩
  · rintro ⟨⟨t, ht, rfl⟩, hc⟩
    refine ⟨mem_triples.2 ⟨?_, hc, ?_⟩, ?_⟩
    · intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ht
      · exact rot_mem ht
      · exact rot_mem (rot_mem ht)
    · intro s hs s' hs' hne
      rcases mem_cells.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
      · have hup : ∀ s ∈ ({up i j, (up i j).image (rot n), ((up i j).image (rot n)).image (rot n)} :
            Finset (Finset (ℕ × ℕ))), ∃ a b, s = up a b := by
          intro s hs
          simp only [mem_insert, mem_singleton] at hs
          rw [rot_up h, rot_up (by omega)] at hs
          rcases hs with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
        obtain ⟨a, b, rfl⟩ := hup s hs
        obtain ⟨c, d, rfl⟩ := hup s' hs'
        exact up_up hne
      · have hdn : ∀ s ∈ ({down i j, (down i j).image (rot n),
            ((down i j).image (rot n)).image (rot n)} : Finset (Finset (ℕ × ℕ))),
            ∃ a b, s = down a b := by
          intro s hs
          simp only [mem_insert, mem_singleton] at hs
          rw [rot_down h, rot_down (by omega)] at hs
          rcases hs with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
        obtain ⟨a, b, rfl⟩ := hdn s hs
        obtain ⟨c, d, rfl⟩ := hdn s' hs'
        exact down_down hne
    · simp only [rotSet, image_insert, image_singleton, rot3_cell ht]
      ext s; simp only [mem_insert, mem_singleton]; tauto

/-! ## Up and down triangles -/

def Rg (n c : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter (fun p => p.1 + p.2 + c < n)

def U (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (Rg n 0).image (fun p => up p.1 p.2)

def D (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (Rg n 1).image (fun p => down p.1 p.2)

theorem cells_eq (n : ℕ) : cells n = U n ∪ D n := by
  simp only [cells, U, D, Rg, add_zero]

theorem mem_U {n a b : ℕ} : up a b ∈ U n ↔ a + b < n := by
  simp only [U, Rg, mem_image, mem_filter, mem_product, mem_range, Prod.exists, up_inj_iff]
  constructor
  · rintro ⟨i, j, ⟨-, h⟩, rfl, rfl⟩; omega
  · intro h; exact ⟨a, b, ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩

theorem mem_D {n a b : ℕ} : down a b ∈ D n ↔ a + b + 1 < n := by
  simp only [D, Rg, mem_image, mem_filter, mem_product, mem_range, Prod.exists, down_inj_iff]
  constructor
  · rintro ⟨i, j, ⟨-, h⟩, rfl, rfl⟩; omega
  · intro h; exact ⟨a, b, ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩

theorem U_cases {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ U n) : ∃ a b, a + b < n ∧ t = up a b := by
  simp only [U, Rg, mem_image, mem_filter, mem_product, mem_range, Prod.exists] at ht
  obtain ⟨a, b, ⟨-, h⟩, rfl⟩ := ht
  exact ⟨a, b, by omega, rfl⟩

theorem D_cases {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ D n) :
    ∃ a b, a + b + 1 < n ∧ t = down a b := by
  simp only [D, Rg, mem_image, mem_filter, mem_product, mem_range, Prod.exists] at ht
  obtain ⟨a, b, ⟨-, h⟩, rfl⟩ := ht
  exact ⟨a, b, h, rfl⟩

theorem disj_UD (n : ℕ) : Disjoint (U n) (D n) := by
  rw [disjoint_left]
  intro t htU htD
  obtain ⟨a, b, -, rfl⟩ := U_cases htU
  obtain ⟨i, j, -, h⟩ := D_cases htD
  exact up_ne_down a b i j h

theorem card_U (n : ℕ) : (U n).card = (Rg n 0).card :=
  card_image_of_injOn (fun p _ q _ h => Prod.ext (up_inj h).1 (up_inj h).2)

theorem card_D (n : ℕ) : (D n).card = (Rg n 1).card :=
  card_image_of_injOn (fun p _ q _ h => Prod.ext (down_inj h).1 (down_inj h).2)

/-! ## Counting lattice points in triangles -/

theorem tri_sum : ∀ m : ℕ, 2 * ∑ a ∈ range m, (m - a) = m * (m + 1)
  | 0 => by simp
  | m + 1 => by
    have e : ∑ a ∈ range (m + 1), (m + 1 - a) = ∑ a ∈ range m, (m - a) + (m + 1) := by
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [e, mul_add, tri_sum m]; ring

theorem tri0 (m : ℕ) :
    2 * ((range m ×ˢ range m).filter (fun p => p.1 + p.2 < m)).card = m * (m + 1) := by
  rw [card_filter, sum_product]
  dsimp only
  have h : ∀ a ∈ range m, (∑ b ∈ range m, if a + b < m then 1 else 0) = m - a := by
    intro a _
    rw [← card_filter]
    have : (range m).filter (fun b => a + b < m) = range (m - a) := by
      ext b; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  rw [sum_congr rfl h, tri_sum]

theorem rg_card (n α β γ : ℕ) :
    2 * ((range n ×ˢ range n).filter
      (fun p => α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n)).card =
      (n - α - β - γ) * (n - α - β - γ + 1) := by
  have e : (range n ×ˢ range n).filter (fun p => α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n) =
      ((range (n - α - β - γ) ×ˢ range (n - α - β - γ)).filter
        (fun p => p.1 + p.2 < n - α - β - γ)).image (fun p => (p.1 + α, p.2 + β)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_range, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -⟩, h1, h2, h3⟩
      exact ⟨a - α, b - β, ⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
    · rintro ⟨x, y, ⟨⟨-, -⟩, h⟩, rfl, rfl⟩
      omega
  rw [e, card_image_of_injective _ (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega))]
  exact tri0 _

theorem rg_gen (n α β γ : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ p : ℕ × ℕ, p.1 < n → p.2 < n → (P p ↔ α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n)) :
    2 * ((range n ×ˢ range n).filter P).card = (n - α - β - γ) * (n - α - β - γ + 1) := by
  rw [filter_congr (q := fun p => α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n) (fun p hp => by
    simp only [mem_product, mem_range] at hp; exact hP p hp.1 hp.2)]
  exact rg_card n α β γ

/-! ## Splitting triples by the number of downward triangles -/

theorem split_one {β : Type*} [DecidableEq β] (U D : Finset β) (hUD : Disjoint U D)
    (R : β → β → Prop) [DecidableRel R] (hRs : ∀ s t, R s t → R t s)
    (hU : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → R s t) (G : Finset β → Prop) [DecidablePred G]
    (hG : ∀ X, G X ↔ ∀ s ∈ X, ∀ t ∈ X, s ≠ t → R s t) :
    (((U ∪ D).powersetCard 3).filter (fun X => G X ∧ (X ∩ D).card = 1)).card =
      ∑ d ∈ D, ((U.filter (fun u => R d u)).card.choose 2) := by
  have heq : ((U ∪ D).powersetCard 3).filter (fun X => G X ∧ (X ∩ D).card = 1) =
      D.biUnion (fun d => ((U.filter (fun u => R d u)).powersetCard 2).image (insert d)) := by
    ext X
    simp only [mem_filter, mem_powersetCard, mem_biUnion, mem_image, hG]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hgood, h1⟩
      obtain ⟨d, hd⟩ := card_eq_one.1 h1
      have hdXD : d ∈ X ∩ D := by rw [hd]; exact mem_singleton_self d
      have hdX : d ∈ X := (mem_inter.1 hdXD).1
      have hdD : d ∈ D := (mem_inter.1 hdXD).2
      refine ⟨d, hdD, X.erase d, ⟨?_, ?_⟩, insert_erase hdX⟩
      · intro s hs
        obtain ⟨hsd, hsX⟩ := mem_erase.1 hs
        rw [mem_filter]
        refine ⟨?_, hgood d hdX s hsX (Ne.symm hsd)⟩
        rcases mem_union.1 (hsub hsX) with h | h
        · exact h
        · exfalso
          have : s ∈ X ∩ D := mem_inter.2 ⟨hsX, h⟩
          rw [hd, mem_singleton] at this
          exact hsd this
      · rw [card_erase_of_mem hdX, hcard]
    · rintro ⟨d, hdD, A, ⟨hAsub, hAcard⟩, rfl⟩
      have hdA : d ∉ A := fun h => disjoint_left.1 hUD (mem_filter.1 (hAsub h)).1 hdD
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro s hs
        rcases mem_insert.1 hs with rfl | h
        · exact mem_union_right _ hdD
        · exact mem_union_left _ (mem_filter.1 (hAsub h)).1
      · rw [card_insert_of_notMem hdA, hAcard]
      · intro s hs t ht hst
        rcases mem_insert.1 hs with rfl | hs'
        · rcases mem_insert.1 ht with rfl | ht'
          · exact absurd rfl hst
          · exact (mem_filter.1 (hAsub ht')).2
        · rcases mem_insert.1 ht with rfl | ht'
          · exact hRs _ _ (mem_filter.1 (hAsub hs')).2
          · exact hU s (mem_filter.1 (hAsub hs')).1 t (mem_filter.1 (hAsub ht')).1 hst
      · rw [card_eq_one]
        refine ⟨d, ?_⟩
        ext s
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | h, hsD⟩
          · rfl
          · exact absurd hsD (disjoint_left.1 hUD (mem_filter.1 (hAsub h)).1)
        · rintro rfl; exact ⟨Or.inl rfl, hdD⟩
  rw [heq, card_biUnion]
  · apply sum_congr rfl
    intro d hd
    have hdU : d ∉ U := fun h => disjoint_left.1 hUD h hd
    rw [card_image_of_injOn, card_powersetCard]
    intro A hA B hB hAB
    have hdA : d ∉ A := fun h => hdU (mem_filter.1 ((mem_powersetCard.1 hA).1 h)).1
    have hdB : d ∉ B := fun h => hdU (mem_filter.1 ((mem_powersetCard.1 hB).1 h)).1
    have hAB' : insert d A = insert d B := hAB
    rw [← erase_insert hdA, ← erase_insert hdB, hAB']
  · intro d hd d' hd' hdd'
    show Disjoint _ _
    rw [disjoint_left]
    intro X hX hX'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hX
    obtain ⟨B, hB, hAB⟩ := mem_image.1 hX'
    have : d ∈ insert d' B := by rw [hAB]; exact mem_insert_self d A
    rcases mem_insert.1 this with h | h
    · exact hdd' h
    · exact disjoint_left.1 hUD (mem_filter.1 ((mem_powersetCard.1 hB).1 h)).1 hd

theorem split_all {β : Type*} [DecidableEq β] (U D : Finset β) (hUD : Disjoint U D)
    (R : β → β → Prop) [DecidableRel R] (hRs : ∀ s t, R s t → R t s)
    (hU : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → R s t) (hD : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → R s t)
    (G : Finset β → Prop) [DecidablePred G]
    (hG : ∀ X, G X ↔ ∀ s ∈ X, ∀ t ∈ X, s ≠ t → R s t) :
    (((U ∪ D).powersetCard 3).filter G).card =
      U.card.choose 3 + ∑ d ∈ D, ((U.filter (fun u => R d u)).card.choose 2) +
        ∑ u ∈ U, ((D.filter (fun d => R u d)).card.choose 2) + D.card.choose 3 := by
  have hsplit : ∀ X : Finset β, X ⊆ U ∪ D → (X ∩ U).card + (X ∩ D).card = X.card := by
    intro X hX
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hUD),
      ← inter_union_distrib_left, inter_eq_left.2 hX]
  rw [card_eq_sum_card_fiberwise (f := fun X => (X ∩ D).card) (t := range 4)]
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, filter_filter]
    congr 1
    congr 1
    congr 1
    · rw [← card_powersetCard]
      congr 1
      ext X
      simp only [mem_filter, mem_powersetCard, card_eq_zero, hG]
      constructor
      · rintro ⟨⟨hsub, hc⟩, -, h0⟩
        refine ⟨fun s hs => ?_, hc⟩
        rcases mem_union.1 (hsub hs) with h | h
        · exact h
        · exfalso
          have : s ∈ X ∩ D := mem_inter.2 ⟨hs, h⟩
          rw [h0] at this
          exact notMem_empty s this
      · rintro ⟨hsub, hc⟩
        refine ⟨⟨hsub.trans subset_union_left, hc⟩,
          fun s hs t ht hst => hU s (hsub hs) t (hsub ht) hst, ?_⟩
        ext s
        simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hs hsD
        exact disjoint_left.1 hUD (hsub hs) hsD
    · exact split_one U D hUD R hRs hU G hG
    · rw [← split_one D U hUD.symm R hRs hD G hG, union_comm D U]
      congr 1
      apply filter_congr
      intro X hX
      have h := hsplit X (mem_powersetCard.1 hX).1
      rw [(mem_powersetCard.1 hX).2] at h
      constructor
      · rintro ⟨hg, h2⟩; exact ⟨hg, by omega⟩
      · rintro ⟨hg, h1⟩; exact ⟨hg, by omega⟩
    · rw [← card_powersetCard]
      congr 1
      ext X
      simp only [mem_filter, mem_powersetCard, hG]
      constructor
      · rintro ⟨⟨hsub, hc⟩, -, h3⟩
        have e : X ∩ D = X := eq_of_subset_of_card_le inter_subset_left (by rw [h3, hc])
        refine ⟨?_, hc⟩
        rw [← e]
        exact inter_subset_right
      · rintro ⟨hsub, hc⟩
        refine ⟨⟨hsub.trans subset_union_right, hc⟩,
          fun s hs t ht hst => hD s (hsub hs) t (hsub ht) hst, ?_⟩
        rw [inter_eq_left.2 hsub, hc]
  · intro X hX
    have hc : X.card = 3 := by
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_powersetCard] at hX
      exact hX.1.2
    simp only [coe_range, Set.mem_Iio, mem_coe, mem_range]
    have := card_le_card (inter_subset_left : X ∩ D ⊆ X)
    omega

end OMA.P397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

theorem triples_card (n : ℕ) : (triples n).card =
    (U n).card.choose 3 + ∑ d ∈ D n, (((U n).filter (fun u => (d ∩ u).card < 2)).card.choose 2) +
      ∑ u ∈ U n, (((D n).filter (fun d => (u ∩ d).card < 2)).card.choose 2) +
        (D n).card.choose 3 := by
  rw [triples, cells_eq]
  apply split_all (U n) (D n) (disj_UD n) (fun s t => (s ∩ t).card < 2)
  · intro s t h; rwa [inter_comm]
  · intro s hs t ht hst
    obtain ⟨a, b, -, rfl⟩ := U_cases hs
    obtain ⟨c, d, -, rfl⟩ := U_cases ht
    exact up_up hst
  · intro s hs t ht hst
    obtain ⟨a, b, -, rfl⟩ := D_cases hs
    obtain ⟨c, d, -, rfl⟩ := D_cases ht
    exact down_down hst
  · intro X; exact Iff.rfl

theorem cls1 {n : ℕ} {d : Finset (ℕ × ℕ)} (hd : d ∈ D n) :
    ((U n).filter (fun u => (d ∩ u).card < 2)).card + 3 = (U n).card := by
  obtain ⟨i, j, h, rfl⟩ := D_cases hd
  rw [← card_filter_add_card_filter_not (s := U n) (fun u => (down i j ∩ u).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ u ∈ U n, (if ¬ (down i j ∩ u).card < 2 then 1 else 0) =
      (if u = up i j then 1 else 0) + (if u = up (i + 1) j then 1 else 0) +
        (if u = up i (j + 1) then 1 else 0) := by
    intro u hu
    obtain ⟨a, b, hab, rfl⟩ := U_cases hu
    rw [inter_comm]
    simp only [ud_iff, up_inj_iff, not_not]
    split_ifs <;> omega
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_eq', mem_U]
  split_ifs <;> omega

theorem cls2 {n a b : ℕ} (hab : a + b < n) :
    ((D n).filter (fun d => (up a b ∩ d).card < 2)).card +
      ((if a + b + 1 < n then 1 else 0) + (if 1 ≤ a then 1 else 0) + (if 1 ≤ b then 1 else 0)) =
      (D n).card := by
  rw [← card_filter_add_card_filter_not (s := D n) (fun d => (up a b ∩ d).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ d ∈ D n, (if ¬ (up a b ∩ d).card < 2 then 1 else 0) =
      (if d = down a b then 1 else 0) +
        (if d = down (a - 1) b then (if 1 ≤ a then 1 else 0) else 0) +
        (if d = down a (b - 1) then (if 1 ≤ b then 1 else 0) else 0) := by
    intro d hd
    obtain ⟨i, j, hij, rfl⟩ := D_cases hd
    simp only [ud_iff, down_inj_iff, not_not]
    split_ifs <;> omega
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_eq', mem_D]
  split_ifs <;> omega

theorem two_choose : ∀ m : ℕ, 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast
    linear_combination two_choose m

theorem six_choose : ∀ m : ℕ, 6 * (m.choose 3 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.choose_succ_succ]; push_cast
    linear_combination 3 * two_choose m + six_choose m

def E1 (n : ℕ) (p : ℕ × ℕ) : ℤ := if p.1 + p.2 + 1 < n then 1 else 0
def E2 (p : ℕ × ℕ) : ℤ := if 1 ≤ p.1 then 1 else 0
def E3 (p : ℕ × ℕ) : ℤ := if 1 ≤ p.2 then 1 else 0

theorem sum_ind (n α β γ : ℕ) (c : ℕ × ℕ → Prop) [DecidablePred c]
    (hc : ∀ p : ℕ × ℕ, p.1 < n → p.2 < n →
      (p.1 + p.2 + 0 < n ∧ c p ↔ α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n)) :
    2 * (∑ p ∈ Rg n 0, if c p then (1 : ℤ) else 0) =
      ((n - α - β - γ : ℕ) : ℤ) * (((n - α - β - γ : ℕ) : ℤ) + 1) := by
  rw [sum_boole, Rg, filter_filter]
  have := rg_gen n α β γ _ hc
  exact_mod_cast this

theorem tr1 (m : ℕ) (k : ℕ) (h : k = m) : ((k : ℕ) : ℤ) * ((k : ℤ) + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
  subst h; rfl

theorem tr2 (m : ℕ) (k : ℕ) (h : k = m - 1) :
    ((k : ℕ) : ℤ) * ((k : ℤ) + 1) = ((m : ℤ) - 1) * (m : ℤ) := by
  subst h
  rcases m with _ | m
  · simp
  · rw [show m + 1 - 1 = m by omega]; push_cast; ring

theorem cardU2 (m : ℕ) : 2 * ((U (m + 1)).card : ℤ) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  rw [card_U]
  have := rg_gen (m + 1) 0 0 0 (fun p => p.1 + p.2 + 0 < m + 1) (fun p _ _ => by simp)
  rw [show m + 1 - 0 - 0 - 0 = m + 1 by omega] at this
  rw [Rg]
  have h2 := congrArg (Nat.cast : ℕ → ℤ) this
  push_cast at h2
  linear_combination h2

theorem cardD2 (m : ℕ) : 2 * ((D (m + 1)).card : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  rw [card_D]
  have := rg_gen (m + 1) 0 0 1 (fun p => p.1 + p.2 + 1 < m + 1) (fun p _ _ => by simp)
  rw [show m + 1 - 0 - 0 - 1 = m by omega] at this
  rw [Rg]; exact_mod_cast this

theorem N_closed (m : ℕ) :
    6 * ((triples (m + 1)).card : ℚ) = ((m : ℚ) + 1) ^ 6 - 12 * ((m : ℚ) + 1) ^ 4 +
      9 * ((m : ℚ) + 1) ^ 3 + 38 * ((m : ℚ) + 1) ^ 2 - 54 * ((m : ℚ) + 1) + 18 := by
  have hU := cardU2 m
  have hD := cardD2 m
  have hS1 : 2 * (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p) = (m : ℤ) * ((m : ℤ) + 1) := by
    unfold E1
    rw [sum_ind (m + 1) 0 0 1 (fun p => p.1 + p.2 + 1 < m + 1) (fun p _ _ => by constructor <;> intro h <;> omega)]
    exact tr1 m _ (by omega)
  have hS2 : 2 * (∑ p ∈ Rg (m + 1) 0, E2 p) = (m : ℤ) * ((m : ℤ) + 1) := by
    unfold E2
    rw [sum_ind (m + 1) 1 0 0 (fun p => 1 ≤ p.1) (fun p _ _ => by constructor <;> intro h <;> omega)]
    exact tr1 m _ (by omega)
  have hS3 : 2 * (∑ p ∈ Rg (m + 1) 0, E3 p) = (m : ℤ) * ((m : ℤ) + 1) := by
    unfold E3
    rw [sum_ind (m + 1) 0 1 0 (fun p => 1 ≤ p.2) (fun p _ _ => by constructor <;> intro h <;> omega)]
    exact tr1 m _ (by omega)
  have hS12 : 2 * (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E2 p) = ((m : ℤ) - 1) * (m : ℤ) := by
    rw [sum_congr rfl (g := fun p => if p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.1 then (1 : ℤ) else 0)
      (fun p _ => by simp only [E1, E2]; split_ifs <;> simp_all)]
    rw [sum_ind (m + 1) 1 0 1 (fun p => p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.1) (fun p _ _ => by constructor <;> intro h <;> omega)]
    exact tr2 m _ (by omega)
  have hS13 : 2 * (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E3 p) = ((m : ℤ) - 1) * (m : ℤ) := by
    rw [sum_congr rfl (g := fun p => if p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.2 then (1 : ℤ) else 0)
      (fun p _ => by simp only [E1, E3]; split_ifs <;> simp_all)]
    rw [sum_ind (m + 1) 0 1 1 (fun p => p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.2) (fun p _ _ => by constructor <;> intro h <;> omega)]
    exact tr2 m _ (by omega)
  have hS23 : 2 * (∑ p ∈ Rg (m + 1) 0, E2 p * E3 p) = ((m : ℤ) - 1) * (m : ℤ) := by
    rw [sum_congr rfl (g := fun p => if 1 ≤ p.1 ∧ 1 ≤ p.2 then (1 : ℤ) else 0)
      (fun p _ => by simp only [E2, E3]; split_ifs <;> simp_all)]
    rw [sum_ind (m + 1) 1 1 0 (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2) (fun p _ _ => by constructor <;> intro h <;> omega)]
    exact tr2 m _ (by omega)
  -- class 1
  have hC1 : 2 * (∑ d ∈ D (m + 1),
      ((((U (m + 1)).filter (fun u => (d ∩ u).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ((D (m + 1)).card : ℤ) * (((U (m + 1)).card : ℤ) - 3) * (((U (m + 1)).card : ℤ) - 4) := by
    have hpt1 : ∀ d ∈ D (m + 1),
        2 * ((((U (m + 1)).filter (fun u => (d ∩ u).card < 2)).card.choose 2 : ℕ) : ℤ) =
        (((U (m + 1)).card : ℤ) - 3) * (((U (m + 1)).card : ℤ) - 4) := by
      intro d hd
      have h1 := cls1 hd
      rw [two_choose]
      have e : ((((U (m + 1)).filter (fun u => (d ∩ u).card < 2)).card : ℕ) : ℤ) =
          ((U (m + 1)).card : ℤ) - 3 := by
        rw [← h1]; push_cast; ring
      rw [e]; ring
    rw [mul_sum, sum_congr rfl hpt1, sum_const, nsmul_eq_mul]
    ring
  -- class 2
  have hsw : (∑ u ∈ U (m + 1),
      ((((D (m + 1)).filter (fun d => (u ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ∑ p ∈ Rg (m + 1) 0,
        ((((D (m + 1)).filter (fun d => (up p.1 p.2 ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ) := by
    unfold U
    rw [sum_image (fun p _ q _ h => Prod.ext (up_inj h).1 (up_inj h).2)]
  have hpt : ∀ p ∈ Rg (m + 1) 0,
      2 * ((((D (m + 1)).filter (fun d => (up p.1 p.2 ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ) =
      ((D (m + 1)).card : ℤ) ^ 2 - ((D (m + 1)).card : ℤ) -
        (2 * ((D (m + 1)).card : ℤ) - 2) * (E1 (m + 1) p + E2 p + E3 p) +
        2 * (E1 (m + 1) p * E2 p + E1 (m + 1) p * E3 p + E2 p * E3 p) := by
    intro p hp
    have hp' : p.1 + p.2 < m + 1 := by simp only [Rg, mem_filter] at hp; omega
    have h2 := cls2 hp'
    rw [two_choose]
    have hm : ((((D (m + 1)).filter (fun d => (up p.1 p.2 ∩ d).card < 2)).card : ℕ) : ℤ) =
        ((D (m + 1)).card : ℤ) - (E1 (m + 1) p + E2 p + E3 p) := by
      rw [← h2]; simp only [E1, E2, E3]; push_cast; split_ifs <;> ring
    rw [hm]; simp only [E1, E2, E3]; split_ifs <;> ring
  have hC2 : 2 * (∑ p ∈ Rg (m + 1) 0,
      ((((D (m + 1)).filter (fun d => (up p.1 p.2 ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ((Rg (m + 1) 0).card : ℤ) * (((D (m + 1)).card : ℤ) ^ 2 - ((D (m + 1)).card : ℤ)) -
        (2 * ((D (m + 1)).card : ℤ) - 2) * ((∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p) +
          (∑ p ∈ Rg (m + 1) 0, E2 p) + (∑ p ∈ Rg (m + 1) 0, E3 p)) +
        2 * ((∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E2 p) +
          (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E3 p) + (∑ p ∈ Rg (m + 1) 0, E2 p * E3 p)) := by
    rw [mul_sum, sum_congr rfl hpt]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have hT := congrArg (fun x : ℕ => (x : ℤ)) (triples_card (m + 1))
  simp only [Nat.cast_add, Nat.cast_sum] at hT
  have h6U := six_choose (U (m + 1)).card
  have h6D := six_choose (D (m + 1)).card
  have hR : ((Rg (m + 1) 0).card : ℤ) = ((U (m + 1)).card : ℤ) := by rw [card_U]
  rw [hsw] at hT
  rw [hR] at hC2
  -- move to ℚ
  have qT := congrArg (Int.cast : ℤ → ℚ) hT
  have qC1 := congrArg (Int.cast : ℤ → ℚ) hC1
  have qC2 := congrArg (Int.cast : ℤ → ℚ) hC2
  have qU := congrArg (Int.cast : ℤ → ℚ) hU
  have qD := congrArg (Int.cast : ℤ → ℚ) hD
  have q6U := congrArg (Int.cast : ℤ → ℚ) h6U
  have q6D := congrArg (Int.cast : ℤ → ℚ) h6D
  have qS1 := congrArg (Int.cast : ℤ → ℚ) hS1
  have qS2 := congrArg (Int.cast : ℤ → ℚ) hS2
  have qS3 := congrArg (Int.cast : ℤ → ℚ) hS3
  have qS12 := congrArg (Int.cast : ℤ → ℚ) hS12
  have qS13 := congrArg (Int.cast : ℤ → ℚ) hS13
  have qS23 := congrArg (Int.cast : ℤ → ℚ) hS23
  push_cast at qT qC1 qC2 qU qD q6U q6D qS1 qS2 qS3 qS12 qS13 qS23
  have eU : ((U (m + 1)).card : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by linarith
  have eD : ((D (m + 1)).card : ℚ) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by linarith
  rw [eU] at qC1 qC2 q6U
  rw [eD] at qC1 qC2 q6D
  linear_combination 6 * qT + q6U + q6D + 3 * qC1 + 3 * qC2 - 3 * (2 * ((m : ℚ) * ((m : ℚ) + 1) / 2) - 2) * (qS1 + qS2 + qS3) / 2 + 3 * (qS12 + qS13 + qS23)

end OMA.P397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

/-- The closed form of 18 a(n) for n ≥ 1. -/
def cf (n : ℕ) : ℤ := (n : ℤ) ^ 6 - 12 * (n : ℤ) ^ 4 + 9 * (n : ℤ) ^ 3 + 42 * (n : ℤ) ^ 2 -
  54 * (n : ℤ) + 18 - (if n % 3 = 0 then 0 else 4)

theorem a_closed (m : ℕ) : 18 * (a (m + 1) : ℤ) = cf (m + 1) := by
  obtain ⟨hT1, hT2⟩ := orb_lemma (triples (m + 1)) (rotSet (m + 1))
    (fun X hX => rotSet_mem hX) (fun X hX => rotSet3 (mem_triples.1 hX).1)
  obtain ⟨hC1, -⟩ := orb_lemma (cells (m + 1)) (fun t => t.image (rot (m + 1)))
    (fun t ht => rot_mem ht) (fun t ht => rot3_cell ht)

  have ha : a (m + 1) = ((triples (m + 1)).image
      (fun x => ({x, rotSet (m + 1) x, rotSet (m + 1) (rotSet (m + 1) x)} :
        Finset (Finset (Finset (ℕ × ℕ)))))).card := rfl
  have hF := congrArg card (fixed_eq (m + 1))
  have hfc := fix_cells (m + 1)
  have hcells : (cells (m + 1)).card = (U (m + 1)).card + (D (m + 1)).card := by
    rw [cells_eq, card_union_of_disjoint (disj_UD (m + 1))]
  have hU := cardU2 m
  have hD := cardD2 m
  have hN := N_closed m
  rw [← ha] at hT2
  have qT1 := congrArg (Nat.cast : ℕ → ℚ) hT1
  have qT2 := congrArg (Nat.cast : ℕ → ℚ) hT2
  have qC1 := congrArg (Nat.cast : ℕ → ℚ) hC1
  have qF := congrArg (Nat.cast : ℕ → ℚ) hF
  have qfc := congrArg (Nat.cast : ℕ → ℚ) hfc
  have qcells := congrArg (Nat.cast : ℕ → ℚ) hcells
  have qU := congrArg (Int.cast : ℤ → ℚ) hU
  have qD := congrArg (Int.cast : ℤ → ℚ) hD
  push_cast at qT1 qT2 qC1 qF qfc qcells qU qD
  have goalq : (18 * (a (m + 1) : ℚ)) = ((cf (m + 1) : ℤ) : ℚ) := by
    unfold cf
    push_cast
    split_ifs at qfc ⊢ with hm
    · linear_combination 18 * qT2 - 6 * qT1 + hN + 12 * qF - 4 * qC1 + 4 * qcells - 4 * qfc +
        2 * qU + 2 * qD
    · linear_combination 18 * qT2 - 6 * qT1 + hN + 12 * qF - 4 * qC1 + 4 * qcells - 4 * qfc +
        2 * qU + 2 * qD
  exact_mod_cast goalq

theorem psi (m k r : ℕ) (h : m % 3 = r) :
    (if (m + k) % 3 = 0 then (0 : ℤ) else 4) = if (r + k) % 3 = 0 then 0 else 4 := by
  rw [show (m + k) % 3 = (r + k) % 3 by omega]

theorem cf_rec (m : ℕ) : cf (m + 10) - 6 * cf (m + 9) + 15 * cf (m + 8) - 21 * cf (m + 7) +
    21 * cf (m + 6) - 21 * cf (m + 5) + 21 * cf (m + 4) - 15 * cf (m + 3) + 6 * cf (m + 2) -
    cf (m + 1) = 0 := by
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  simp only [cf]
  rcases h with h | h | h <;> simp only [psi m _ _ h] <;> norm_num <;> ring

theorem a_zero : a 0 = 0 := by
  simp [a, triples, cells]

theorem a_val (m v : ℕ) (h : cf (m + 1) = 18 * (v : ℤ)) : a (m + 1) = v := by
  have := a_closed m
  rw [h] at this
  omega

open PowerSeries in
theorem coeff_term (b : ℕ → ℤ) (c : ℤ) (j n : ℕ) :
    coeff n (PowerSeries.mk b * (C c * X ^ j)) = if j ≤ n then b (n - j) * c else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  split_ifs
  · rw [coeff_mul_C, coeff_mk]
  · rfl

open PowerSeries in
theorem gf_b : PowerSeries.mk (fun n => (a (n + 1) : ℤ)) * (C (1 : ℤ) * X ^ 0 +
    C (-6 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 + C (-21 : ℤ) * X ^ 3 + C (21 : ℤ) * X ^ 4 +
    C (-21 : ℤ) * X ^ 5 + C (21 : ℤ) * X ^ 6 + C (-15 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 +
    C (-1 : ℤ) * X ^ 9) = C (0 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 + C (7 : ℤ) * X ^ 2 +
    C (52 : ℤ) * X ^ 3 + C (42 : ℤ) * X ^ 4 + C (28 : ℤ) * X ^ 5 + C (-10 : ℤ) * X ^ 6 +
    C (-1 : ℤ) * X ^ 7 + C (1 : ℤ) * X ^ 8 := by
  have v1 : a 1 = 0 := a_val 0 0 (by norm_num [cf])
  have v2 : a 2 = 1 := a_val 1 1 (by norm_num [cf])
  have v3 : a 3 = 13 := a_val 2 13 (by norm_num [cf])
  have v4 : a 4 = 115 := a_val 3 115 (by norm_num [cf])
  have v5 : a 5 = 558 := a_val 4 558 (by norm_num [cf])
  have v6 : a 6 = 1903 := a_val 5 1903 (by norm_num [cf])
  have v7 : a 7 = 5201 := a_val 6 5201 (by norm_num [cf])
  have v8 : a 8 = 12215 := a_val 7 12215 (by norm_num [cf])
  have v9 : a 9 = 25678 := a_val 8 25678 (by norm_num [cf])
  ext n
  simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
  rcases lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := a_closed k
    have h1 := a_closed (k + 1)
    have h2 := a_closed (k + 2)
    have h3 := a_closed (k + 3)
    have h4 := a_closed (k + 4)
    have h5 := a_closed (k + 5)
    have h6 := a_closed (k + 6)
    have h7 := a_closed (k + 7)
    have h8 := a_closed (k + 8)
    have h9 := a_closed (k + 9)
    have hr := cf_rec k
    simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [Nat.reduceLeDiff, if_true, Nat.reduceSubDiff, Nat.add_assoc, Nat.reduceAdd,
      Nat.reduceEqDiff, if_false, Nat.sub_zero, zero_le]
    apply mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by norm_num)
    linear_combination h9 - 6 * h8 + 15 * h7 - 21 * h6 + 21 * h5 - 21 * h4 + 21 * h3 -
      15 * h2 + 6 * h1 - h0 + hr

open PowerSeries in
theorem main_proof : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 + X + X ^ 2) * (1 - X) ^ 7) =
      X ^ 2 * (1 + 7 * X + 52 * X ^ 2 + 42 * X ^ 3 + 28 * X ^ 4 - 10 * X ^ 5 - X ^ 6 + X ^ 7) := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) =
      X ^ 1 * PowerSeries.mk (fun n => (a (n + 1) : ℤ)) := by
    ext n
    rw [coeff_X_pow_mul', coeff_mk]
    split_ifs with h
    · rw [coeff_mk, Nat.sub_add_cancel h]
    · have : n = 0 := by omega
      subst this
      simp [a_zero]
  have e2 : ((1 + X + X ^ 2) * (1 - X) ^ 7 : PowerSeries ℤ) = C (1 : ℤ) * X ^ 0 +
      C (-6 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 + C (-21 : ℤ) * X ^ 3 + C (21 : ℤ) * X ^ 4 +
      C (-21 : ℤ) * X ^ 5 + C (21 : ℤ) * X ^ 6 + C (-15 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 +
      C (-1 : ℤ) * X ^ 9 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [e1, e2, mul_assoc, gf_b]
  simp only [map_ofNat, map_one, map_neg, map_zero]
  ring

end OMA.P397730

theorem OMA.solution : type_of% @OMA.S_oeis_a397730.main := OMA.P397730.main_proof
