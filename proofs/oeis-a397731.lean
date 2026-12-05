import OMAStatements.S_oeis_a397731

namespace OMA.P397731

open OMA.S_oeis_a397731 Finset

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

end OMA.P397731

namespace OMA.P397731

open OMA.S_oeis_a397731 Finset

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

end OMA.P397731

namespace OMA.P397731

open OMA.S_oeis_a397731 Finset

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

end OMA.P397731

namespace OMA.P397731

open OMA.S_oeis_a397731 Finset

/-- The closed form of 18 a(n) for n ≥ 1. -/
def cf (n : ℕ) : ℤ := (n : ℤ) ^ 6 - 12 * (n : ℤ) ^ 4 + 9 * (n : ℤ) ^ 3 + 42 * (n : ℤ) ^ 2 -
  54 * (n : ℤ) + 18 - (if n % 3 = 0 then 0 else 4)

def a3 (n : ℕ) : ℕ := ((triples n).image (fun x => ({x, rotSet n x, rotSet n (rotSet n x)} :
    Finset (Finset (Finset (ℕ × ℕ)))))).card

theorem a_closed (m : ℕ) : 18 * (a3 (m + 1) : ℤ) = cf (m + 1) := by
  obtain ⟨hT1, hT2⟩ := orb_lemma (triples (m + 1)) (rotSet (m + 1))
    (fun X hX => rotSet_mem hX) (fun X hX => rotSet3 (mem_triples.1 hX).1)
  obtain ⟨hC1, -⟩ := orb_lemma (cells (m + 1)) (fun t => t.image (rot (m + 1)))
    (fun t ht => rot_mem ht) (fun t ht => rot3_cell ht)

  have ha : a3 (m + 1) = ((triples (m + 1)).image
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
  have goalq : (18 * (a3 (m + 1) : ℚ)) = ((cf (m + 1) : ℤ) : ℚ) := by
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

end OMA.P397731

namespace OMA.P397731

open OMA.S_oeis_a397731 Finset

/-! ## Orbits of the dihedral group of order 6 -/

theorem orb6 {α : Type*} [DecidableEq α] (S : Finset α) (r s : α → α)
    (hr : ∀ x ∈ S, r x ∈ S) (hs : ∀ x ∈ S, s x ∈ S) (h3 : ∀ x ∈ S, r (r (r x)) = x)
    (h2 : ∀ x ∈ S, s (s x) = x) (hsr : ∀ x ∈ S, s (r x) = r (r (s x))) :
    2 * (S.image (fun x => ({x, r x, r (r x), s x, r (s x), r (r (s x))} : Finset α))).card =
      (S.image (fun x => ({x, r x, r (r x)} : Finset α))).card +
        (S.filter (fun x => s x = x)).card := by
  set o3 : α → Finset α := fun x => {x, r x, r (r x)} with ho3
  set o6 : α → Finset α := fun x => {x, r x, r (r x), s x, r (s x), r (r (s x))} with ho6
  have hsrr : ∀ x ∈ S, s (r (r x)) = r (s x) := by
    intro x hx
    rw [hsr _ (hr x hx), hsr x hx, h3 _ (hs x hx)]
  have o6_eq : ∀ x, o6 x = o3 x ∪ o3 (s x) := by
    intro x; ext w; simp only [ho3, ho6, mem_union, mem_insert, mem_singleton]; tauto
  have o3_eq : ∀ x ∈ S, ∀ z ∈ o3 x, o3 z = o3 x := by
    intro x hx z hz
    simp only [ho3, mem_insert, mem_singleton] at hz
    have h4 : r (r (r (r x))) = r x := by rw [h3 x hx]
    rcases hz with rfl | rfl | rfl
    · rfl
    · simp only [ho3, h3 _ hx]
      ext w; simp only [mem_insert, mem_singleton]; tauto
    · simp only [ho3, h3 _ hx, h4]
      ext w; simp only [mem_insert, mem_singleton]; tauto
  have s_o3 : ∀ x ∈ S, (o3 x).image s = o3 (s x) := by
    intro x hx
    simp only [ho3, image_insert, image_singleton, hsr x hx, hsrr x hx]
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have s_mem : ∀ x ∈ S, ∀ z ∈ o3 x, s z ∈ o3 (s x) := by
    intro x hx z hz; rw [← s_o3 x hx]; exact mem_image_of_mem s hz
  have self3 : ∀ y, y ∈ o3 y := by intro y; simp [ho3]
  have o6_iff : ∀ x ∈ S, ∀ y ∈ S, o6 y = o6 x ↔ (o3 y = o3 x ∨ o3 y = o3 (s x)) := by
    intro x hx y hy
    constructor
    · intro h
      have : y ∈ o6 x := by rw [← h, o6_eq, mem_union]; exact Or.inl (self3 y)
      rw [o6_eq, mem_union] at this
      rcases this with h' | h'
      · exact Or.inl (o3_eq x hx y h')
      · exact Or.inr (o3_eq (s x) (hs x hx) y h')
    · rintro (h | h)
      · have hy' : y ∈ o3 x := by rw [← h]; exact self3 y
        have e : o3 (s y) = o3 (s x) := o3_eq (s x) (hs x hx) (s y) (s_mem x hx y hy')
        rw [o6_eq, o6_eq, h, e]
      · have hy' : y ∈ o3 (s x) := by rw [← h]; exact self3 y
        have e : o3 (s y) = o3 x := by
          have := o3_eq (s (s x)) (hs _ (hs x hx)) (s y) (s_mem (s x) (hs x hx) y hy')
          rwa [h2 x hx] at this
        rw [o6_eq, o6_eq, h, e, union_comm]
  have hΨ : ∀ x ∈ S, o3 x ∪ (o3 x).image s = o6 x := by
    intro x hx; rw [s_o3 x hx, o6_eq]
  have fib : ∀ x ∈ S, (S.image o3).filter (fun Y => Y ∪ Y.image s = o6 x) = {o3 x, o3 (s x)} := by
    intro x hx
    ext Y
    simp only [mem_filter, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hY⟩
      rw [hΨ y hy] at hY
      exact (o6_iff x hx y hy).1 hY
    · rintro (rfl | rfl)
      · exact ⟨⟨x, hx, rfl⟩, hΨ x hx⟩
      · refine ⟨⟨s x, hs x hx, rfl⟩, ?_⟩
        rw [hΨ (s x) (hs x hx), o6_eq, o6_eq, h2 x hx, union_comm]
  have inv_iff : ∀ x ∈ S, ((o3 x).image s = o3 x ↔ o3 (s x) = o3 x) := by
    intro x hx; rw [s_o3 x hx]
  have key : ∀ Z ∈ S.image o6, ((S.image o3).filter (fun Y => Y ∪ Y.image s = Z)).card +
      (((S.image o3).filter (fun Y => Y.image s = Y)).filter
        (fun Y => Y ∪ Y.image s = Z)).card = 2 := by
    intro Z hZ
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hZ
    rw [filter_comm, fib x hx]
    by_cases hxs : o3 (s x) = o3 x
    · rw [hxs, insert_eq_of_mem (mem_singleton_self _), card_singleton, filter_singleton,
        if_pos ((inv_iff x hx).2 hxs), card_singleton]
    · rw [card_insert_of_notMem (by rw [mem_singleton]; exact fun h => hxs h.symm), card_singleton]
      rw [filter_eq_empty_iff.2 ?_, card_empty]
      intro Y hY
      simp only [mem_insert, mem_singleton] at hY
      rcases hY with rfl | rfl
      · rw [inv_iff x hx]; exact hxs
      · rw [inv_iff (s x) (hs x hx), h2 x hx]; exact fun h => hxs h.symm
  have H2 : (S.filter (fun x => s x = x)).card =
      ((S.image o3).filter (fun Y => Y.image s = Y)).card := by
    have himg : (S.filter (fun x => s x = x)).image o3 =
        (S.image o3).filter (fun Y => Y.image s = Y) := by
      ext Y
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rw [inv_iff x hx, hfx]
      · rintro ⟨⟨x, hx, rfl⟩, hinv⟩
        rw [inv_iff x hx] at hinv
        have hsx : s x ∈ o3 x := by rw [← hinv]; exact self3 (s x)
        simp only [ho3, mem_insert, mem_singleton] at hsx
        rcases hsx with h | h | h
        · exact ⟨x, ⟨hx, h⟩, rfl⟩
        · refine ⟨r (r x), ⟨hr _ (hr x hx), ?_⟩, o3_eq x hx _ (by simp [ho3])⟩
          rw [hsrr x hx, h]
        · refine ⟨r x, ⟨hr x hx, ?_⟩, o3_eq x hx _ (by simp [ho3])⟩
          rw [hsr x hx, h, h3 _ hx]
    rw [← himg, card_image_of_injOn]
    intro x hx y hy hxy
    have hx' := mem_filter.1 hx
    have hy' := mem_filter.1 hy
    have hyx : y ∈ o3 x := by
      have : o3 x = o3 y := hxy
      rw [this]; exact self3 y
    simp only [ho3, mem_insert, mem_singleton] at hyx
    rcases hyx with h | h | h
    · exact h.symm
    · have e1 : s (r x) = r x := by rw [← h]; exact hy'.2
      rw [hsr x hx'.1, hx'.2] at e1
      have e2 : r (r (r x)) = r (r x) := congrArg r e1
      rw [h3 x hx'.1] at e2
      exact (e2.trans e1).trans h.symm
    · have e1 : s (r (r x)) = r (r x) := by rw [← h]; exact hy'.2
      rw [hsrr x hx'.1, hx'.2] at e1
      have e2 : r (r x) = r (r (r x)) := congrArg r e1
      rw [h3 x hx'.1] at e2
      exact e2.symm.trans h.symm
  have H1 := card_eq_sum_card_fiberwise (f := fun Y : Finset α => Y ∪ Y.image s)
    (s := S.image o3) (t := S.image o6) (by
      intro Y hY
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hY
      beta_reduce
      rw [hΨ x hx]; exact mem_image_of_mem o6 hx)
  have H3 := card_eq_sum_card_fiberwise (f := fun Y : Finset α => Y ∪ Y.image s)
    (s := (S.image o3).filter (fun Y => Y.image s = Y)) (t := S.image o6) (by
      intro Y hY
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_filter.1 hY).1
      beta_reduce
      rw [hΨ x hx]; exact mem_image_of_mem o6 hx)
  beta_reduce at H1 H3
  rw [H2, H1, H3, ← sum_add_distrib, sum_congr rfl key, sum_const, smul_eq_mul, mul_comm]

/-! ## The reflection -/

theorem refl_up (i j : ℕ) : (up i j).image refl = up j i := by
  ext ⟨x, y⟩
  simp only [up, OMA.S_oeis_a397731.refl, image_insert, image_singleton, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor <;> intro h' <;> omega

theorem refl_down (i j : ℕ) : (down i j).image refl = down j i := by
  ext ⟨x, y⟩
  simp only [down, OMA.S_oeis_a397731.refl, image_insert, image_singleton, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor <;> intro h' <;> omega

theorem refl_refl (v : ℕ × ℕ) : refl (refl v) = v := rfl

theorem refl_inj : Function.Injective refl := fun v w h => by
  rw [← refl_refl v, h, refl_refl]

theorem sig_sig (t : Finset (ℕ × ℕ)) : (t.image refl).image refl = t := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := t)]
  congr 1

theorem sig_mem {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ cells n) : t.image refl ∈ cells n := by
  rcases mem_cells.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · rw [refl_up]; exact mem_cells.2 (Or.inl ⟨j, i, by omega, rfl⟩)
  · rw [refl_down]; exact mem_cells.2 (Or.inr ⟨j, i, by omega, rfl⟩)

theorem sig_inter (s t : Finset (ℕ × ℕ)) :
    (s.image refl ∩ t.image refl).card = (s ∩ t).card := by
  rw [← image_inter s t refl_inj, card_image_of_injective _ refl_inj]

theorem reflSet_mem {n : ℕ} {X : Finset (Finset (ℕ × ℕ))} (hX : X ∈ triples n) :
    reflSet X ∈ triples n := by
  rw [mem_triples] at hX ⊢
  obtain ⟨hsub, hcard, hncs⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    exact sig_mem (hsub hs)
  · rw [reflSet, card_image_of_injOn]
    · exact hcard
    · intro s _ t _ hst
      have := congrArg (fun u => u.image refl) hst
      simpa only [sig_sig] using this
  · intro s' hs' t' ht' hne
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    have hst : s ≠ t := fun h => hne (by rw [h])
    rw [sig_inter]
    exact hncs s hs t ht hst

theorem reflSet2 (X : Finset (Finset (ℕ × ℕ))) : reflSet (reflSet X) = X := by
  simp only [reflSet, image_image]
  conv_rhs => rw [← image_id (s := X)]
  apply image_congr
  intro t _
  simp only [Function.comp, id, sig_sig]

theorem refl_rot {n : ℕ} {v : ℕ × ℕ} (h : v.1 + v.2 ≤ n) :
    refl (rot n v) = rot n (rot n (refl v)) := by
  obtain ⟨x, y⟩ := v
  simp only [rot, OMA.S_oeis_a397731.refl, Prod.mk.injEq] at h ⊢
  omega

theorem reflSet_rotSet {n : ℕ} {X : Finset (Finset (ℕ × ℕ))} (hX : X ⊆ cells n) :
    reflSet (rotSet n X) = rotSet n (rotSet n (reflSet X)) := by
  simp only [reflSet, rotSet, image_image]
  apply image_congr
  intro t ht
  simp only [Function.comp, image_image]
  apply image_congr
  intro v hv
  simp only [Function.comp]
  exact refl_rot (cell_bound (hX (mem_coe.1 ht)) (mem_coe.1 hv))

/-! ## Triples fixed by the reflection -/

def ax (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (cells n).filter (fun t => t.image refl = t)

def off (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (cells n).filter (fun t => ¬ t.image refl = t)

def AU (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (range ((n + 1) / 2)).image (fun i => up i i)

def AD (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (range (n / 2)).image (fun i => down i i)

def fixT (n : ℕ) : Finset (Finset (Finset (ℕ × ℕ))) :=
  (triples n).filter (fun X => reflSet X = X)

theorem ax_eq (n : ℕ) : ax n = AU n ∪ AD n := by
  ext t
  simp only [ax, AU, AD, mem_filter, mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨ht, hf⟩
    rcases mem_cells.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
    · rw [refl_up, up_inj_iff] at hf
      exact Or.inl ⟨i, by omega, by rw [show j = i by omega]⟩
    · rw [refl_down, down_inj_iff] at hf
      exact Or.inr ⟨i, by omega, by rw [show j = i by omega]⟩
  · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩)
    · exact ⟨mem_cells.2 (Or.inl ⟨i, i, by omega, rfl⟩), refl_up i i⟩
    · exact ⟨mem_cells.2 (Or.inr ⟨i, i, by omega, rfl⟩), refl_down i i⟩

theorem card_AU (n : ℕ) : (AU n).card = (n + 1) / 2 := by
  rw [AU, card_image_of_injective _ (fun i j h => (up_inj h).1), card_range]

theorem card_AD (n : ℕ) : (AD n).card = n / 2 := by
  rw [AD, card_image_of_injective _ (fun i j h => (down_inj h).1), card_range]

theorem disj_AUD (n : ℕ) : Disjoint (AU n) (AD n) := by
  rw [disjoint_left]
  intro t ht ht'
  obtain ⟨i, -, rfl⟩ := mem_image.1 ht
  obtain ⟨j, -, h⟩ := mem_image.1 ht'
  exact up_ne_down i i j j h.symm

theorem mem_AU {n i j : ℕ} : up i j ∈ AU n ↔ i = j ∧ i + i < n := by
  simp only [AU, mem_image, mem_range, up_inj_iff]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩; omega
  · rintro ⟨rfl, h⟩; exact ⟨i, by omega, rfl, rfl⟩

theorem mem_AD {n i j : ℕ} : down i j ∈ AD n ↔ i = j ∧ i + i + 1 < n := by
  simp only [AD, mem_image, mem_range, down_inj_iff]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩; omega
  · rintro ⟨rfl, h⟩; exact ⟨i, by omega, rfl, rfl⟩

theorem typeI_eq (n : ℕ) : (fixT n).filter (fun X => X ⊆ ax n) =
    ((AU n ∪ AD n).powersetCard 3).filter NoCommonSide := by
  rw [← ax_eq]
  ext X
  simp only [fixT, mem_filter, mem_triples, mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨_, hc, hn⟩, _⟩, hsub⟩; exact ⟨⟨hsub, hc⟩, hn⟩
  · rintro ⟨⟨hsub, hc⟩, hn⟩
    refine ⟨⟨⟨fun t ht => (mem_filter.1 (hsub ht)).1, hc, hn⟩, ?_⟩, hsub⟩
    unfold reflSet
    conv_rhs => rw [← image_id (s := X)]
    apply image_congr
    intro t ht
    exact (mem_filter.1 (hsub (mem_coe.1 ht))).2

theorem typeI_card (n : ℕ) : (((AU n ∪ AD n).powersetCard 3).filter NoCommonSide).card =
    (AU n).card.choose 3 + ∑ d ∈ AD n, (((AU n).filter (fun u => (d ∩ u).card < 2)).card.choose 2) +
      ∑ u ∈ AU n, (((AD n).filter (fun d => (u ∩ d).card < 2)).card.choose 2) +
        (AD n).card.choose 3 := by
  apply split_all (AU n) (AD n) (disj_AUD n) (fun s t => (s ∩ t).card < 2)
  · intro s t h; rwa [inter_comm]
  · intro s hs t ht hst
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs
    obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    exact up_up hst
  · intro s hs t ht hst
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs
    obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    exact down_down hst
  · intro X; exact Iff.rfl

theorem clsA1 {n i : ℕ} (hi : i < n / 2) :
    ((AU n).filter (fun u => (down i i ∩ u).card < 2)).card + 1 = (AU n).card := by
  rw [← card_filter_add_card_filter_not (s := AU n) (fun u => (down i i ∩ u).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ u ∈ AU n, (if ¬ (down i i ∩ u).card < 2 then 1 else 0) =
      (if u = up i i then 1 else 0) := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := mem_image.1 hu
    rw [inter_comm]
    simp only [ud_iff, up_inj_iff, not_not]
    split_ifs <;> omega
  rw [sum_congr rfl e]
  simp only [sum_ite_eq', mem_AU, true_and, and_true]
  split_ifs <;> omega

theorem clsA2 {n i : ℕ} (hi : i < (n + 1) / 2) :
    ((AD n).filter (fun d => (up i i ∩ d).card < 2)).card + (if i + i + 1 < n then 1 else 0) =
      (AD n).card := by
  rw [← card_filter_add_card_filter_not (s := AD n) (fun d => (up i i ∩ d).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ d ∈ AD n, (if ¬ (up i i ∩ d).card < 2 then 1 else 0) =
      (if d = down i i then 1 else 0) := by
    intro d hd
    obtain ⟨j, -, rfl⟩ := mem_image.1 hd
    simp only [ud_iff, down_inj_iff, not_not]
    split_ifs <;> omega
  rw [sum_congr rfl e]
  simp only [sum_ite_eq', mem_AD, true_and, and_true]

theorem off_cases {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ off n) :
    (∃ a b, a ≠ b ∧ a + b < n ∧ t = up a b) ∨ (∃ a b, a ≠ b ∧ a + b + 1 < n ∧ t = down a b) := by
  obtain ⟨hc, hf⟩ := mem_filter.1 ht
  rcases mem_cells.1 hc with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · rw [refl_up, up_inj_iff] at hf
    exact Or.inl ⟨i, j, by omega, h, rfl⟩
  · rw [refl_down, down_inj_iff] at hf
    exact Or.inr ⟨i, j, by omega, h, rfl⟩

theorem mem_off_up {n a b : ℕ} : up a b ∈ off n ↔ a ≠ b ∧ a + b < n := by
  rw [off, mem_filter, refl_up, up_inj_iff, mem_cells]
  constructor
  · rintro ⟨⟨i, j, h, e⟩ | ⟨i, j, h, e⟩, hf⟩
    · obtain ⟨rfl, rfl⟩ := up_inj e; omega
    · exact absurd e.symm (up_ne_down a b i j)
  · rintro ⟨hab, h⟩; exact ⟨Or.inl ⟨a, b, h, rfl⟩, by omega⟩

theorem mem_off_down {n a b : ℕ} : down a b ∈ off n ↔ a ≠ b ∧ a + b + 1 < n := by
  rw [off, mem_filter, refl_down, down_inj_iff, mem_cells]
  constructor
  · rintro ⟨⟨i, j, h, e⟩ | ⟨i, j, h, e⟩, hf⟩
    · exact absurd e (up_ne_down i j a b)
    · obtain ⟨rfl, rfl⟩ := down_inj e; omega
  · rintro ⟨hab, h⟩; exact ⟨Or.inr ⟨a, b, h, rfl⟩, by omega⟩

theorem off_up {n i : ℕ} (hi : i + i < n) :
    ((off n).filter (fun t => (up i i ∩ t).card < 2)).card + (if 1 ≤ i then 2 else 0) =
      (off n).card := by
  rw [← card_filter_add_card_filter_not (s := off n) (fun t => (up i i ∩ t).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ t ∈ off n, (if ¬ (up i i ∩ t).card < 2 then 1 else 0) =
      (if t = down (i - 1) i then (if 1 ≤ i then 1 else 0) else 0) +
        (if t = down i (i - 1) then (if 1 ≤ i then 1 else 0) else 0) := by
    intro t ht
    rcases off_cases ht with ⟨a, b, hab, h, rfl⟩ | ⟨a, b, hab, h, rfl⟩
    · have hne : up i i ≠ up a b := by rw [Ne, up_inj_iff]; omega
      rw [if_neg (not_not.2 (up_up hne)), if_neg (up_ne_down _ _ _ _), if_neg (up_ne_down _ _ _ _)]
    · simp only [ud_iff, down_inj_iff, not_not]
      split_ifs <;> omega
  rw [sum_congr rfl e, sum_add_distrib]
  simp only [sum_ite_eq', mem_off_down, true_and, and_true]
  split_ifs <;> omega

theorem off_down {n i : ℕ} (hi : i + i + 1 < n) :
    ((off n).filter (fun t => (down i i ∩ t).card < 2)).card + 2 = (off n).card := by
  rw [← card_filter_add_card_filter_not (s := off n) (fun t => (down i i ∩ t).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ t ∈ off n, (if ¬ (down i i ∩ t).card < 2 then 1 else 0) =
      (if t = up (i + 1) i then 1 else 0) + (if t = up i (i + 1) then 1 else 0) := by
    intro t ht
    rcases off_cases ht with ⟨a, b, hab, h, rfl⟩ | ⟨a, b, hab, h, rfl⟩
    · rw [inter_comm]
      simp only [ud_iff, up_inj_iff, not_not]
      split_ifs <;> omega
    · have hne : down i i ≠ down a b := by rw [Ne, down_inj_iff]; omega
      rw [if_neg (not_not.2 (down_down hne)), if_neg (fun h => up_ne_down _ _ _ _ h.symm),
        if_neg (fun h => up_ne_down _ _ _ _ h.symm)]
  rw [sum_congr rfl e, sum_add_distrib]
  simp only [sum_ite_eq', mem_off_up, true_and, and_true]
  split_ifs <;> omega

theorem typeII_card (n : ℕ) : 2 * ((fixT n).filter (fun X => ¬ X ⊆ ax n)).card =
    ∑ c ∈ ax n, ((off n).filter (fun t => (c ∩ t).card < 2)).card := by
  set Q := (ax n ×ˢ off n).filter (fun p => (p.1 ∩ p.2).card < 2) with hQ
  set g : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) → Finset (Finset (ℕ × ℕ)) :=
    fun p => {p.1, p.2, p.2.image refl} with hg
  have hQc : Q.card = ∑ c ∈ ax n, ((off n).filter (fun t => (c ∩ t).card < 2)).card := by
    rw [hQ, card_filter, sum_product]
    apply sum_congr rfl; intro c _; rw [card_filter]
  have ax_fix : ∀ c ∈ ax n, c.image refl = c := fun c hc => (mem_filter.1 hc).2
  have off_nfix : ∀ t ∈ off n, t.image refl ≠ t := fun t ht => (mem_filter.1 ht).2
  have off_cells : ∀ t ∈ off n, t ∈ cells n := fun t ht => (mem_filter.1 ht).1
  have ax_cells : ∀ t ∈ ax n, t ∈ cells n := fun t ht => (mem_filter.1 ht).1
  have off_sig : ∀ t ∈ off n, t.image refl ∈ off n := fun t ht =>
    mem_filter.2 ⟨sig_mem (off_cells t ht), by rw [sig_sig]; exact fun h => off_nfix t ht h.symm⟩
  have ax_ne_off : ∀ c ∈ ax n, ∀ t ∈ off n, c ≠ t := fun c hc t ht h =>
    off_nfix t ht (h ▸ ax_fix c hc)
  have R_sig : ∀ c ∈ ax n, ∀ t : Finset (ℕ × ℕ), (c ∩ t.image refl).card = (c ∩ t).card := by
    intro c hc t
    conv_lhs => rw [← ax_fix c hc]
    exact sig_inter c t
  have tt : ∀ t ∈ off n, (t ∩ t.image refl).card < 2 := by
    intro t ht
    rcases off_cases ht with ⟨a, b, hab, h, rfl⟩ | ⟨a, b, hab, h, rfl⟩
    · rw [refl_up]; apply up_up; rw [Ne, up_inj_iff]; omega
    · rw [refl_down]; apply down_down; rw [Ne, down_inj_iff]; omega
  have himg : Q.image g = (fixT n).filter (fun X => ¬ X ⊆ ax n) := by
    ext X
    simp only [hQ, hg, mem_image, mem_filter, mem_product, Prod.exists, fixT, mem_triples]
    constructor
    · rintro ⟨c, t, ⟨⟨hc, ht⟩, hR⟩, rfl⟩
      have hst := off_sig t ht
      have h1 := ax_ne_off c hc t ht
      have h2 := ax_ne_off c hc _ hst
      have h3 : t ≠ t.image refl := fun h => off_nfix t ht h.symm
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact ax_cells _ hc
        · exact off_cells _ ht
        · exact off_cells _ hst
      · rw [card_eq_three]; exact ⟨c, t, t.image refl, h1, h2, h3, rfl⟩
      · intro s hs s' hs' hne
        simp only [mem_insert, mem_singleton] at hs hs'
        rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hne
          | exact hR
          | (rw [inter_comm]; exact hR)
          | (rw [R_sig _ hc]; exact hR)
          | (rw [inter_comm, R_sig _ hc]; exact hR)
          | exact tt _ ht
          | (rw [inter_comm]; exact tt _ ht)
      · simp only [reflSet, image_insert, image_singleton, ax_fix c hc, sig_sig]
        ext s; simp only [mem_insert, mem_singleton]; tauto
      · intro hsub
        have := hsub (mem_insert_of_mem (mem_insert_self t _))
        exact ax_ne_off _ this t ht rfl
    · rintro ⟨⟨⟨hsub, hcard, hncs⟩, hfix⟩, hnot⟩
      obtain ⟨t, htX, htA⟩ := not_subset.1 hnot
      have ht : t ∈ off n :=
        mem_filter.2 ⟨hsub htX, fun h => htA (mem_filter.2 ⟨hsub htX, h⟩)⟩
      have hσ : ∀ s ∈ X, s.image refl ∈ X := by
        intro s hs; rw [← hfix]; exact mem_image_of_mem _ hs
      have hst := hσ t htX
      have h3 : t.image refl ≠ t := off_nfix t ht
      have hcard2 : ((X.erase t).erase (t.image refl)).card = 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨h3, hst⟩), card_erase_of_mem htX, hcard]
      obtain ⟨c, hc⟩ := card_eq_one.1 hcard2
      have hcmem : c ∈ (X.erase t).erase (t.image refl) := by rw [hc]; exact mem_singleton_self c
      simp only [mem_erase] at hcmem
      obtain ⟨hc1, hc2, hcX⟩ := hcmem
      have hcfix : c.image refl = c := by
        have hσc := hσ c hcX
        by_contra hne
        have hmem : c.image refl ∈ (X.erase t).erase (t.image refl) := by
          simp only [mem_erase]
          refine ⟨?_, ?_, hσc⟩
          · intro h; apply hc2; rw [← sig_sig c, h, sig_sig]
          · intro h; apply hc1; rw [← sig_sig c, h]
        rw [hc, mem_singleton] at hmem
        exact hne hmem
      have hcA : c ∈ ax n := mem_filter.2 ⟨hsub hcX, hcfix⟩
      refine ⟨c, t, ⟨⟨hcA, ht⟩, hncs c hcX t htX hc2⟩, ?_⟩
      apply eq_of_subset_of_card_le
      · intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hcX
        · exact htX
        · exact hst
      · rw [hcard, card_eq_three.2 ⟨c, t, t.image refl, hc2, hc1, h3.symm, rfl⟩]
  have hfib : ∀ X ∈ Q.image g, (Q.filter (fun p => g p = X)).card = 2 := by
    intro X hX
    obtain ⟨⟨c, t⟩, hp, rfl⟩ := mem_image.1 hX
    simp only [hQ, mem_filter, mem_product] at hp
    obtain ⟨⟨hc, ht⟩, hR⟩ := hp
    have hst := off_sig t ht
    have h3 : t ≠ t.image refl := fun h => off_nfix t ht h.symm
    have e : Q.filter (fun p => g p = g (c, t)) = {(c, t), (c, t.image refl)} := by
      ext ⟨c', t'⟩
      simp only [hQ, hg, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hc', ht'⟩, _⟩, heq⟩
        have hc'X : c' ∈ ({c, t, t.image refl} : Finset (Finset (ℕ × ℕ))) := by
          rw [← heq]; exact mem_insert_self _ _
        have ht'X : t' ∈ ({c, t, t.image refl} : Finset (Finset (ℕ × ℕ))) := by
          rw [← heq]; exact mem_insert_of_mem (mem_insert_self _ _)
        simp only [mem_insert, mem_singleton] at hc'X ht'X
        have ec : c' = c := by
          rcases hc'X with h | h | h
          · exact h
          · exact absurd h (ax_ne_off c' hc' t ht)
          · exact absurd h (ax_ne_off c' hc' _ hst)
        rcases ht'X with h | h | h
        · exact absurd h.symm (ax_ne_off c hc t' ht')
        · exact Or.inl ⟨ec, h⟩
        · exact Or.inr ⟨ec, h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hc, ht⟩, hR⟩, rfl⟩
        · refine ⟨⟨⟨hc, hst⟩, by rw [R_sig _ hc]; exact hR⟩, ?_⟩
          simp only [sig_sig]
          ext s; simp only [mem_insert, mem_singleton]; tauto
    rw [e, card_insert_of_notMem (by
      simp only [mem_singleton, Prod.mk.injEq, not_and]; exact fun _ => h3), card_singleton]
  rw [← hQc, card_eq_sum_card_image g Q, sum_congr rfl hfib, sum_const, smul_eq_mul, himg,
    mul_comm]

end OMA.P397731

namespace OMA.P397731

open OMA.S_oeis_a397731 Finset

theorem fix_card (m : ℕ) : 6 * ((fixT (m + 1)).card : ℚ) =
    ((m : ℚ) + 1) * (m : ℚ) * ((m : ℚ) - 1) - 6 * (((m + 1) / 2 : ℕ) : ℚ) * ((m : ℚ) - 1) +
      3 * ((m : ℚ) + 1) ^ 2 * (m : ℚ) - 6 * (m : ℚ) := by
  have hF := (card_filter_add_card_filter_not (s := fixT (m + 1)) (fun X => X ⊆ ax (m + 1))).symm
  have hTI := typeI_card (m + 1)
  rw [← typeI_eq] at hTI
  have hTII := typeII_card (m + 1)
  have hau := card_AU (m + 1)
  have had := card_AD (m + 1)
  have hsum : (AU (m + 1)).card + (AD (m + 1)).card = m + 1 := by rw [hau, had]; omega
  have hA1 : 2 * (∑ d ∈ AD (m + 1),
      ((((AU (m + 1)).filter (fun u => (d ∩ u).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ((AD (m + 1)).card : ℤ) * (((AU (m + 1)).card : ℤ) - 1) * (((AU (m + 1)).card : ℤ) - 2) := by
    have hpt : ∀ d ∈ AD (m + 1),
        2 * ((((AU (m + 1)).filter (fun u => (d ∩ u).card < 2)).card.choose 2 : ℕ) : ℤ) =
        (((AU (m + 1)).card : ℤ) - 1) * (((AU (m + 1)).card : ℤ) - 2) := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hd
      rw [mem_range] at hi
      have h1 := clsA1 hi
      rw [two_choose]
      have e : ((((AU (m + 1)).filter (fun u => (down i i ∩ u).card < 2)).card : ℕ) : ℤ) =
          ((AU (m + 1)).card : ℤ) - 1 := by
        rw [← h1]; push_cast; ring
      rw [e]; ring
    rw [mul_sum, sum_congr rfl hpt, sum_const, nsmul_eq_mul]
    ring
  have hA2 : 2 * (∑ u ∈ AU (m + 1),
      ((((AD (m + 1)).filter (fun d => (u ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ((AU (m + 1)).card : ℤ) * (((AD (m + 1)).card : ℤ) * (((AD (m + 1)).card : ℤ) - 1)) -
        2 * (((AD (m + 1)).card : ℤ) - 1) * ((AD (m + 1)).card : ℤ) := by
    have hsw : (∑ u ∈ AU (m + 1),
        ((((AD (m + 1)).filter (fun d => (u ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ)) =
        ∑ i ∈ range ((m + 1 + 1) / 2),
          ((((AD (m + 1)).filter (fun d => (up i i ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ) := by
      unfold AU
      rw [sum_image (fun i _ j _ h => (up_inj h).1)]
    have hpt : ∀ i ∈ range ((m + 1 + 1) / 2),
        2 * ((((AD (m + 1)).filter (fun d => (up i i ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ) =
        ((AD (m + 1)).card : ℤ) * (((AD (m + 1)).card : ℤ) - 1) -
          2 * (((AD (m + 1)).card : ℤ) - 1) * (if i + i + 1 < m + 1 then (1 : ℤ) else 0) := by
      intro i hi
      rw [mem_range] at hi
      have h2 := clsA2 hi
      rw [two_choose]
      have e : ((((AD (m + 1)).filter (fun d => (up i i ∩ d).card < 2)).card : ℕ) : ℤ) =
          ((AD (m + 1)).card : ℤ) - (if i + i + 1 < m + 1 then (1 : ℤ) else 0) := by
        rw [← h2]; push_cast; split_ifs <;> ring
      rw [e]; split_ifs <;> ring
    have hE : (∑ i ∈ range ((m + 1 + 1) / 2), (if i + i + 1 < m + 1 then (1 : ℤ) else 0)) =
        ((AD (m + 1)).card : ℤ) := by
      rw [sum_boole, had]
      have : (range ((m + 1 + 1) / 2)).filter (fun i => i + i + 1 < m + 1) =
          range ((m + 1) / 2) := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
    rw [hsw, mul_sum, sum_congr rfl hpt, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hE,
      card_range, ← hau]
  have hTII' : (∑ c ∈ ax (m + 1), ((off (m + 1)).filter (fun t => (c ∩ t).card < 2)).card : ℤ) =
      ((AU (m + 1)).card : ℤ) * ((off (m + 1)).card : ℤ) - 2 * (((AU (m + 1)).card : ℤ) - 1) +
        ((AD (m + 1)).card : ℤ) * (((off (m + 1)).card : ℤ) - 2) := by
    rw [ax_eq, sum_union (disj_AUD (m + 1))]
    have e1 : (∑ c ∈ AU (m + 1), ((off (m + 1)).filter (fun t => (c ∩ t).card < 2)).card : ℤ) =
        ∑ i ∈ range ((m + 1 + 1) / 2), (((off (m + 1)).card : ℤ) - (if 1 ≤ i then 2 else 0)) := by
      unfold AU
      rw [sum_image (fun i _ j _ h => (up_inj h).1)]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have h := off_up (n := m + 1) (i := i) (by omega)
      rw [← h]; push_cast; split_ifs <;> ring
    have e2 : (∑ c ∈ AD (m + 1), ((off (m + 1)).filter (fun t => (c ∩ t).card < 2)).card : ℤ) =
        ∑ i ∈ range ((m + 1) / 2), (((off (m + 1)).card : ℤ) - 2) := by
      unfold AD
      rw [sum_image (fun i _ j _ h => (down_inj h).1)]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have h := off_down (n := m + 1) (i := i) (by omega)
      rw [← h]; push_cast; ring
    have e3 : (∑ i ∈ range ((m + 1 + 1) / 2), (if 1 ≤ i then (2 : ℤ) else 0)) =
        2 * (((m + 1 + 1) / 2 : ℕ) : ℤ) - 2 := by
      have : ∀ i ∈ range ((m + 1 + 1) / 2), (if 1 ≤ i then (2 : ℤ) else 0) =
          2 * (if 1 ≤ i then (1 : ℤ) else 0) := by
        intro i _; split_ifs <;> ring
      rw [sum_congr rfl this, ← mul_sum, sum_boole]
      have h2 : (range ((m + 1 + 1) / 2)).filter (fun i => 1 ≤ i) =
          (range ((m + 1 + 1) / 2)).erase 0 := by
        ext i; simp only [mem_filter, mem_erase, mem_range]; omega
      rw [h2, card_erase_of_mem (by rw [mem_range]; omega), card_range]
      have : 1 ≤ (m + 1 + 1) / 2 := by omega
      push_cast [Nat.cast_sub this]; ring
    push_cast
    rw [e1, e2, sum_sub_distrib, sum_const, sum_const, e3, card_range, card_range, nsmul_eq_mul,
      nsmul_eq_mul, ← hau, ← had]
    ring
  have hoff : (off (m + 1)).card + ((AU (m + 1)).card + (AD (m + 1)).card) = (m + 1) ^ 2 := by
    have h1 := card_filter_add_card_filter_not (s := cells (m + 1))
      (fun t => t.image OMA.S_oeis_a397731.refl = t)
    have h2 : (ax (m + 1)).card = (AU (m + 1)).card + (AD (m + 1)).card := by
      rw [ax_eq, card_union_of_disjoint (disj_AUD (m + 1))]
    have h3 : (cells (m + 1)).card = (U (m + 1)).card + (D (m + 1)).card := by
      rw [cells_eq, card_union_of_disjoint (disj_UD (m + 1))]
    have hU := cardU2 m
    have hD := cardD2 m
    have q : ((off (m + 1)).card : ℤ) + ((AU (m + 1)).card + (AD (m + 1)).card) =
        ((m : ℤ) + 1) ^ 2 := by
      have e : (ax (m + 1)).card + (off (m + 1)).card = (cells (m + 1)).card := h1
      have e' := congrArg (Nat.cast : ℕ → ℤ) e
      have h2' := congrArg (Nat.cast : ℕ → ℤ) h2
      have h3' := congrArg (Nat.cast : ℕ → ℤ) h3
      push_cast at e' h2' h3'
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination 2 * e' - 2 * h2' + 2 * h3' + hU + hD
    exact_mod_cast q
  have h6au := six_choose (AU (m + 1)).card
  have h6ad := six_choose (AD (m + 1)).card
  have qF := congrArg (Nat.cast : ℕ → ℚ) hF
  have qTI := congrArg (Nat.cast : ℕ → ℚ) hTI
  have qTII := congrArg (Nat.cast : ℕ → ℚ) hTII
  have qsum := congrArg (Nat.cast : ℕ → ℚ) hsum
  have qoff := congrArg (Nat.cast : ℕ → ℚ) hoff
  have qA1 := congrArg (Int.cast : ℤ → ℚ) hA1
  have qA2 := congrArg (Int.cast : ℤ → ℚ) hA2
  have qII := congrArg (Int.cast : ℤ → ℚ) hTII'
  have q6au := congrArg (Int.cast : ℤ → ℚ) h6au
  have q6ad := congrArg (Int.cast : ℤ → ℚ) h6ad
  push_cast at qF qTI qTII qsum qoff qA1 qA2 qII q6au q6ad
  rw [← had]
  have eau : ((AU (m + 1)).card : ℚ) = (m : ℚ) + 1 - ((AD (m + 1)).card : ℚ) := by linarith
  have eoff : ((off (m + 1)).card : ℚ) = ((m : ℚ) + 1) ^ 2 - ((m : ℚ) + 1) := by linarith
  rw [eau] at qA1 qA2 qII q6au
  rw [eoff] at qII
  rw [qII] at qTII
  linear_combination 6 * qF + 6 * qTI + q6au + q6ad + 3 * qA1 + 3 * qA2 + 3 * qTII

def cf731 (n : ℕ) : ℤ := cf n + 3 * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) -
  6 * ((n / 2 : ℕ) : ℤ) * ((n : ℤ) - 2) + 3 * (n : ℤ) ^ 2 * ((n : ℤ) - 1) - 6 * ((n : ℤ) - 1))

theorem a_closed731 (m : ℕ) : 36 * (a (m + 1) : ℤ) = cf731 (m + 1) := by
  have h6 := orb6 (triples (m + 1)) (rotSet (m + 1)) reflSet (fun X hX => rotSet_mem hX)
    (fun X hX => reflSet_mem hX) (fun X hX => rotSet3 (mem_triples.1 hX).1)
    (fun X _ => reflSet2 X) (fun X hX => reflSet_rotSet (mem_triples.1 hX).1)
  have ha : a (m + 1) = ((triples (m + 1)).image (fun x => ({x, rotSet (m + 1) x,
      rotSet (m + 1) (rotSet (m + 1) x), reflSet x, rotSet (m + 1) (reflSet x),
      rotSet (m + 1) (rotSet (m + 1) (reflSet x))} : Finset (Finset (Finset (ℕ × ℕ)))))).card :=
    rfl
  have ha3 : a3 (m + 1) = ((triples (m + 1)).image (fun x => ({x, rotSet (m + 1) x,
      rotSet (m + 1) (rotSet (m + 1) x)} : Finset (Finset (Finset (ℕ × ℕ)))))).card := rfl
  have hfx : fixT (m + 1) = (triples (m + 1)).filter (fun x => reflSet x = x) := rfl
  rw [← ha, ← ha3, ← hfx] at h6
  have h3 := a_closed m
  have hF := fix_card m
  have q6 := congrArg (Nat.cast : ℕ → ℚ) h6
  have q3 := congrArg (Int.cast : ℤ → ℚ) h3
  push_cast at q6 q3
  have goalq : (36 * (a (m + 1) : ℚ)) = ((cf731 (m + 1) : ℤ) : ℚ) := by
    unfold cf731
    generalize hk : (m + 1) / 2 = k at hF ⊢
    push_cast
    linear_combination 18 * q6 + q3 + 3 * hF
  exact_mod_cast goalq

theorem d2 (q c : ℕ) : (6 * q + c) / 2 = 3 * q + c / 2 := by omega

theorem m3 (q c : ℕ) : (6 * q + c) % 3 = c % 3 := by omega

theorem cf731_rec (m : ℕ) : (1) * cf731 (m + 12) + (-4) * cf731 (m + 11) + (4) * cf731 (m + 10) + (3) * cf731 (m + 9) + (-6) * cf731 (m + 8) + (0) * cf731 (m + 7) + (0) * cf731 (m + 6) + (6) * cf731 (m + 5) + (-3) * cf731 (m + 4) + (-4) * cf731 (m + 3) + (4) * cf731 (m + 2) + (-1) * cf731 (m + 1) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ m = 6 * q + r :=
    ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 6).symm⟩
  interval_cases r
  all_goals
    simp only [cf731, cf, Nat.add_assoc, Nat.reduceAdd, d2, m3, Nat.reduceDiv, Nat.reduceMod]
    norm_num
    ring

theorem a_zero : a 0 = 0 := by
  simp [a, triples, cells]

theorem a_val (m v : ℕ) (h : cf731 (m + 1) = 36 * (v : ℤ)) : a (m + 1) = v := by
  have := a_closed731 m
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
theorem gf_b : PowerSeries.mk (fun n => (a (n + 1) : ℤ)) * (C (1 : ℤ) * X ^ 0 + C (-4 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 3 + C (-6 : ℤ) * X ^ 4 + C (0 : ℤ) * X ^ 5 + C (0 : ℤ) * X ^ 6 + C (6 : ℤ) * X ^ 7 + C (-3 : ℤ) * X ^ 8 + C (-4 : ℤ) * X ^ 9 + C (4 : ℤ) * X ^ 10 + C (-1 : ℤ) * X ^ 11) = C (0 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 + C (6 : ℤ) * X ^ 2 + C (32 : ℤ) * X ^ 3 + C (75 : ℤ) * X ^ 4 + C (78 : ℤ) * X ^ 5 + C (49 : ℤ) * X ^ 6 + C (4 : ℤ) * X ^ 7 + C (-3 : ℤ) * X ^ 8 + C (-3 : ℤ) * X ^ 9 + C (1 : ℤ) * X ^ 10 := by
  have v1 : a 1 = 0 := a_val 0 0 (by norm_num [cf731, cf])
  have v2 : a 2 = 1 := a_val 1 1 (by norm_num [cf731, cf])
  have v3 : a 3 = 10 := a_val 2 10 (by norm_num [cf731, cf])
  have v4 : a 4 = 68 := a_val 3 68 (by norm_num [cf731, cf])
  have v5 : a 5 = 304 := a_val 4 304 (by norm_num [cf731, cf])
  have v6 : a 6 = 998 := a_val 5 998 (by norm_num [cf731, cf])
  have v7 : a 7 = 2681 := a_val 6 2681 (by norm_num [cf731, cf])
  have v8 : a 8 = 6232 := a_val 7 6232 (by norm_num [cf731, cf])
  have v9 : a 9 = 13025 := a_val 8 13025 (by norm_num [cf731, cf])
  have v10 : a 10 = 25057 := a_val 9 25057 (by norm_num [cf731, cf])
  have v11 : a 11 = 45145 := a_val 10 45145 (by norm_num [cf731, cf])
  ext n
  simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
  rcases lt_or_ge n 11 with h | h
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := a_closed731 (k + 0)
    have h1 := a_closed731 (k + 1)
    have h2 := a_closed731 (k + 2)
    have h3 := a_closed731 (k + 3)
    have h4 := a_closed731 (k + 4)
    have h5 := a_closed731 (k + 5)
    have h6 := a_closed731 (k + 6)
    have h7 := a_closed731 (k + 7)
    have h8 := a_closed731 (k + 8)
    have h9 := a_closed731 (k + 9)
    have h10 := a_closed731 (k + 10)
    have h11 := a_closed731 (k + 11)
    have hr := cf731_rec k
    simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    simp only [Nat.reduceLeDiff, if_true, Nat.reduceSubDiff, Nat.add_assoc, Nat.reduceAdd,
      Nat.reduceEqDiff, if_false, Nat.sub_zero, zero_le]
    apply mul_left_cancel₀ (show (36 : ℤ) ≠ 0 by norm_num)
    linear_combination (1) * h11 + (-4) * h10 + (4) * h9 + (3) * h8 + (-6) * h7 + (0) * h6 + (0) * h5 + (6) * h4 + (-3) * h3 + (-4) * h2 + (4) * h1 + (-1) * h0 + hr

open PowerSeries in
theorem main_proof : PowerSeries.mk (fun n => (a n : ℤ)) *
    ((X ^ 2 + X + 1) * (X + 1) ^ 2 * (1 - X) ^ 7) =
      X ^ 2 * (1 + 6 * X + 32 * X ^ 2 + 75 * X ^ 3 + 78 * X ^ 4 + 49 * X ^ 5 + 4 * X ^ 6 -
        3 * X ^ 7 - 3 * X ^ 8 + X ^ 9) := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) =
      X ^ 1 * PowerSeries.mk (fun n => (a (n + 1) : ℤ)) := by
    ext n
    rw [coeff_X_pow_mul', coeff_mk]
    split_ifs with h
    · rw [coeff_mk, Nat.sub_add_cancel h]
    · have : n = 0 := by omega
      subst this
      simp [a_zero]
  have e2 : ((X ^ 2 + X + 1) * (X + 1) ^ 2 * (1 - X) ^ 7 : PowerSeries ℤ) = C (1 : ℤ) * X ^ 0 + C (-4 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 3 + C (-6 : ℤ) * X ^ 4 + C (0 : ℤ) * X ^ 5 + C (0 : ℤ) * X ^ 6 + C (6 : ℤ) * X ^ 7 + C (-3 : ℤ) * X ^ 8 + C (-4 : ℤ) * X ^ 9 + C (4 : ℤ) * X ^ 10 + C (-1 : ℤ) * X ^ 11 := by
    simp only [map_neg, map_one, map_ofNat, map_zero]
    ring
  rw [e1, e2, mul_assoc, gf_b]
  simp only [map_ofNat, map_one, map_neg, map_zero]
  ring

end OMA.P397731

theorem OMA.solution : type_of% @OMA.S_oeis_a397731.main := OMA.P397731.main_proof
