import OMAStatements.S_oeis_a397732

namespace OMA.P397732

open OMA.S_oeis_a397732 Finset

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

theorem cell_nonempty {n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ∈ cells n) : t.Nonempty := by
  rcases mem_cells.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · exact ⟨(i, j), mem_up.2 (Or.inl rfl)⟩
  · exact ⟨(i + 1, j), mem_down.2 (Or.inl rfl)⟩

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
  have b : ∀ x ∈ (s : Set (ℕ × ℕ)) ∪ (t : Set (ℕ × ℕ)), x.1 + x.2 ≤ n := by
    rintro x (hx | hx)
    · exact cell_bound hs (mem_coe.1 hx)
    · exact cell_bound ht (mem_coe.1 hx)
  rw [← rot3 (b v hv), ← rot3 (b w hw), hvw]

theorem rot_disj {n : ℕ} {s t : Finset (ℕ × ℕ)} (hs : s ∈ cells n) (ht : t ∈ cells n)
    (h : Disjoint s t) : Disjoint (s.image (rot n)) (t.image (rot n)) := by
  rw [disjoint_iff_inter_eq_empty] at h ⊢
  rw [← image_inter_of_injOn s t (rot_injOn hs ht), h, image_empty]

theorem mem_triples {n : ℕ} {X : Finset (Finset (ℕ × ℕ))} :
    X ∈ triples n ↔ X ⊆ cells n ∧ X.card = 3 ∧ NoCommonPoint X := by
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
    exact rot_disj (hsub hs) (hsub ht) (hncs s hs t ht hst)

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
    · simp only [ho, h3 x hx]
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

/-! ## The index model of the cells -/

def cl (p : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) := if p.1 = 0 then up p.2.1 p.2.2 else down p.2.1 p.2.2

def Ix (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range 2 ×ˢ range n ×ˢ range n).filter (fun p => p.2.1 + p.2.2 + p.1 < n)

theorem mem_Ix {n : ℕ} {p : ℕ × ℕ × ℕ} : p ∈ Ix n ↔ p.1 < 2 ∧ p.2.1 + p.2.2 + p.1 < n := by
  simp only [Ix, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨h1, -, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega, by omega⟩, h2⟩

theorem cells_eq (n : ℕ) : cells n = (Ix n).image cl := by
  ext t
  rw [mem_cells, mem_image]
  constructor
  · rintro (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · exact ⟨(0, i, j), mem_Ix.2 ⟨by omega, by simpa using h⟩, by simp [cl]⟩
    · exact ⟨(1, i, j), mem_Ix.2 ⟨by omega, by simpa using h⟩, by simp [cl]⟩
  · rintro ⟨⟨k, i, j⟩, hp, rfl⟩
    rw [mem_Ix] at hp
    simp only at hp
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl ⟨i, j, by omega, by simp [cl]⟩
    · exact Or.inr ⟨i, j, by omega, by simp [cl]⟩

theorem cl_injOn (n : ℕ) : Set.InjOn cl (Ix n : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨k, i, j⟩ hp ⟨k', i', j'⟩ hq h
  rw [mem_coe, mem_Ix] at hp hq
  simp only at hp hq
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    rcases (by omega : k' = 0 ∨ k' = 1) with rfl | rfl <;> simp [cl] at h
  · rw [up_inj_iff] at h; rw [h.1, h.2]
  · exact absurd h (up_ne_down _ _ _ _)
  · exact absurd h.symm (up_ne_down _ _ _ _)
  · rw [down_inj_iff] at h; rw [h.1, h.2]

/-- Two cells meet iff the hexagonal distance of their (tripled) centres is at most 4. -/
def Rel (p q : ℕ × ℕ × ℕ) : Prop :=
  3 * q.2.1 + q.1 ≤ 3 * p.2.1 + p.1 + 4 ∧ 3 * p.2.1 + p.1 ≤ 3 * q.2.1 + q.1 + 4 ∧
  3 * q.2.2 + q.1 ≤ 3 * p.2.2 + p.1 + 4 ∧ 3 * p.2.2 + p.1 ≤ 3 * q.2.2 + q.1 + 4 ∧
  3 * (q.2.1 + q.2.2) + 2 * q.1 ≤ 3 * (p.2.1 + p.2.2) + 2 * p.1 + 4 ∧
  3 * (p.2.1 + p.2.2) + 2 * p.1 ≤ 3 * (q.2.1 + q.2.2) + 2 * q.1 + 4

instance (p q : ℕ × ℕ × ℕ) : Decidable (Rel p q) := by unfold Rel; infer_instance

theorem rel_symm {p q : ℕ × ℕ × ℕ} : Rel p q ↔ Rel q p := by
  unfold Rel; constructor <;> intro h <;> omega

theorem meet_uu (a b i j : ℕ) : ¬ Disjoint (up a b) (up i j) ↔ Rel (0, a, b) (0, i, j) := by
  rw [not_disjoint_iff]
  unfold Rel
  constructor
  · rintro ⟨⟨x, y⟩, h1, h2⟩
    simp only [mem_up, Prod.mk.injEq] at h1 h2
    dsimp only
    omega
  · intro h
    dsimp only at h
    refine ⟨(max a i, max b j), ?_, ?_⟩ <;> simp only [mem_up, Prod.mk.injEq] <;> omega

theorem meet_dd (a b i j : ℕ) : ¬ Disjoint (down a b) (down i j) ↔ Rel (1, a, b) (1, i, j) := by
  rw [not_disjoint_iff]
  unfold Rel
  constructor
  · rintro ⟨⟨x, y⟩, h1, h2⟩
    simp only [mem_down, Prod.mk.injEq] at h1 h2
    dsimp only
    omega
  · intro h
    dsimp only at h
    refine ⟨(min a i + 1, min b j + 1), ?_, ?_⟩ <;> simp only [mem_down, Prod.mk.injEq] <;> omega

theorem meet_ud (a b i j : ℕ) : ¬ Disjoint (up a b) (down i j) ↔ Rel (0, a, b) (1, i, j) := by
  rw [not_disjoint_iff]
  unfold Rel
  constructor
  · rintro ⟨⟨x, y⟩, h1, h2⟩
    simp only [mem_up, mem_down, Prod.mk.injEq] at h1 h2
    dsimp only
    omega
  · intro h
    dsimp only at h
    by_cases h0 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h0
      exact ⟨(i + 1, j), mem_up.2 (Or.inr (Or.inl rfl)), mem_down.2 (Or.inl rfl)⟩
    · refine ⟨(max a i, max b j), ?_, ?_⟩ <;> simp only [mem_up, mem_down, Prod.mk.injEq] <;> omega

theorem meet_iff {p q : ℕ × ℕ × ℕ} (hp : p.1 < 2) (hq : q.1 < 2) :
    ¬ Disjoint (cl p) (cl q) ↔ Rel p q := by
  obtain ⟨k, a, b⟩ := p
  obtain ⟨k', i, j⟩ := q
  simp only at hp hq
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    rcases (by omega : k' = 0 ∨ k' = 1) with rfl | rfl <;> simp only [cl, if_pos, if_neg,
      one_ne_zero, not_false_eq_true]
  · exact meet_uu a b i j
  · exact meet_ud a b i j
  · rw [disjoint_comm, meet_ud, rel_symm]
  · exact meet_dd a b i j

/-! ## Generic counting -/

theorem six_count {β : Type*} [DecidableEq β] (S : Finset β) (D : β → β → Prop) [DecidableRel D]
    (hirr : ∀ s ∈ S, ¬ D s s) (hsym : ∀ s t, D s t → D t s) :
    ((S ×ˢ S ×ˢ S).filter (fun p => D p.1 p.2.1 ∧ D p.1 p.2.2 ∧ D p.2.1 p.2.2)).card =
      6 * ((S.powersetCard 3).filter (fun X => ∀ s ∈ X, ∀ t ∈ X, s ≠ t → D s t)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p => ({p.1, p.2.1, p.2.2} : Finset β))
    (t := (S.powersetCard 3).filter (fun X => ∀ s ∈ X, ∀ t ∈ X, s ≠ t → D s t))]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro X hX
    rw [mem_filter, mem_powersetCard] at hX
    obtain ⟨⟨hsub, hcard⟩, hgood⟩ := hX
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hcard
    have ha : a ∈ S := hsub (by simp)
    have hb : b ∈ S := hsub (by simp)
    have hc : c ∈ S := hsub (by simp)
    have dab := hgood a (by simp) b (by simp) hab
    have dac := hgood a (by simp) c (by simp) hac
    have dbc := hgood b (by simp) c (by simp) hbc
    have dba := hsym _ _ dab
    have dca := hsym _ _ dac
    have dcb := hsym _ _ dbc
    have e : ((S ×ˢ S ×ˢ S).filter (fun p => D p.1 p.2.1 ∧ D p.1 p.2.2 ∧ D p.2.1 p.2.2)).filter
        (fun p => ({p.1, p.2.1, p.2.2} : Finset β) = {a, b, c}) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨s, t, u⟩
      simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hs, ht, hu⟩, hst, hsu, htu⟩, heq⟩
        have hs' : s ∈ ({a, b, c} : Finset β) := by rw [← heq]; simp
        have ht' : t ∈ ({a, b, c} : Finset β) := by rw [← heq]; simp
        have hu' : u ∈ ({a, b, c} : Finset β) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hs' ht' hu'
        rcases hs' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
          rcases hu' with rfl | rfl | rfl <;> first
            | exact absurd hst (hirr _ ‹_›) | exact absurd hsu (hirr _ ‹_›)
            | exact absurd htu (hirr _ ‹_›) | simp
      · have e1 : ∀ x y z : β, ({x, y, z} : Finset β) = {y, x, z} := fun x y z => insert_comm _ _ _
        have e2 : ∀ x y z : β, ({x, y, z} : Finset β) = {x, z, y} := fun x y z => by
          rw [pair_comm]
        rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb, hc⟩, dab, dac, dbc⟩, rfl⟩
        · exact ⟨⟨⟨ha, hc, hb⟩, dac, dab, dcb⟩, e2 _ _ _⟩
        · exact ⟨⟨⟨hb, ha, hc⟩, dba, dbc, dac⟩, e1 _ _ _⟩
        · exact ⟨⟨⟨hb, hc, ha⟩, dbc, dba, dca⟩, by rw [e2, e1]⟩
        · exact ⟨⟨⟨hc, ha, hb⟩, dca, dcb, dab⟩, by rw [e1, e2]⟩
        · exact ⟨⟨⟨hc, hb, ha⟩, dcb, dca, dba⟩, by rw [e1, e2, e1]⟩
    rw [e]
    simp [card_insert_of_notMem, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_product,
      mem_powersetCard] at hp ⊢
    obtain ⟨⟨hs, ht, hu⟩, hst, hsu, htu⟩ := hp
    have n1 : p.1 ≠ p.2.1 := fun h => hirr _ hs (h ▸ hst)
    have n2 : p.1 ≠ p.2.2 := fun h => hirr _ hs (h ▸ hsu)
    have n3 : p.2.1 ≠ p.2.2 := fun h => hirr _ ht (h ▸ htu)
    refine ⟨⟨?_, card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩⟩, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | assumption | exact hsym _ _ ‹_›

theorem expand3 {β : Type*} (S : Finset β) (w : β → β → ℤ) (hw : ∀ s t, w s t = w t s) :
    ∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S, (1 - w s t) * (1 - w s u) * (1 - w t u) =
      (S.card : ℤ) ^ 3 - 3 * (S.card : ℤ) * ∑ s ∈ S, ∑ t ∈ S, w s t +
        3 * ∑ s ∈ S, (∑ t ∈ S, w s t) ^ 2 -
          ∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S, w s t * w s u * w t u := by
  have e1 : ∀ s t u, (1 - w s t) * (1 - w s u) * (1 - w t u) = 1 - w s t - w s u - w t u +
      w s t * w s u + w s t * w t u + w s u * w t u - w s t * w s u * w t u := by
    intros; ring
  simp only [e1, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S, w s t * w s u = ∑ s ∈ S, (∑ t ∈ S, w s t) ^ 2 := by
    apply sum_congr rfl; intro s _
    rw [sq, sum_mul_sum]
  have h2 : ∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S, w s t * w t u = ∑ s ∈ S, (∑ t ∈ S, w s t) ^ 2 := by
    simp only [← mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro t _
    rw [← sum_mul, sq]
    congr 1
    apply sum_congr rfl; intro i _; exact hw i t
  have h3 : ∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S, w s u * w t u = ∑ s ∈ S, (∑ t ∈ S, w s t) ^ 2 := by
    rw [← h2]
    apply sum_congr rfl; intro s _
    rw [sum_comm]
    apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro t _
    rw [hw t u]
  rw [h1, h2, h3]
  simp only [sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
  ring

theorem fib_sum {α : Type*} (Q : Finset α) (h : α → ℕ) (g : ℕ → ℤ) (M : ℕ)
    (hM : ∀ q ∈ Q, h q < M) :
    ∑ q ∈ Q, g (h q) = ∑ m ∈ range M, ((Q.filter (fun q => h q = m)).card : ℤ) * g m := by
  rw [← sum_fiberwise_of_maps_to (s := Q) (t := range M) (g := h)
    (fun q hq => mem_range.2 (hM q hq))]
  apply sum_congr rfl; intro m _
  rw [sum_congr rfl (g := fun _ => g m) (fun q hq => by rw [(mem_filter.1 hq).2]), sum_const,
    nsmul_eq_mul]

/-! ## Neighbourhoods through offsets -/

def Off (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range 2 ×ˢ range 3 ×ˢ range 3).filter (fun o => Rel (k, 1, 1) o)

def shift (p o : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (o.1, p.2.1 + o.2.1 - 1, p.2.2 + o.2.2 - 1)

def Val (n : ℕ) (p o : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ p.2.1 + o.2.1 ∧ 1 ≤ p.2.2 + o.2.2 ∧ p.2.1 + o.2.1 + (p.2.2 + o.2.2) + o.1 < n + 2

instance (n : ℕ) (p o : ℕ × ℕ × ℕ) : Decidable (Val n p o) := by unfold Val; infer_instance

theorem mem_Off {k : ℕ} {o : ℕ × ℕ × ℕ} :
    o ∈ Off k ↔ (o.1 < 2 ∧ o.2.1 < 3 ∧ o.2.2 < 3) ∧ Rel (k, 1, 1) o := by
  simp only [Off, mem_filter, mem_product, mem_range]

theorem enum {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ Ix n) (F : ℕ × ℕ × ℕ → ℤ) :
    ∑ q ∈ Ix n, (if Rel p q then F q else 0) =
      ∑ o ∈ Off p.1, (if Val n p o then F (shift p o) else 0) := by
  rw [← sum_filter, ← sum_filter]
  have e : (Ix n).filter (Rel p) = ((Off p.1).filter (Val n p)).image (shift p) := by
    ext ⟨k', i', j'⟩
    obtain ⟨k, i, j⟩ := p
    rw [mem_Ix] at hp
    simp only [mem_filter, mem_image, mem_Ix, mem_Off, Rel, Val, shift,
      Prod.exists, Prod.mk.injEq] at hp ⊢
    constructor
    · rintro ⟨hq, hR⟩
      exact ⟨k', i' + 1 - i, j' + 1 - j, ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩,
        by omega⟩, by omega, by omega, by omega⟩
    · rintro ⟨a, b, c, ⟨⟨⟨h1, h2, h3⟩, hR⟩, hV⟩, rfl, rfl, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      omega
  rw [e, sum_image]
  rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 h
  simp only [coe_filter, mem_filter, Val, shift, Prod.mk.injEq, Set.mem_ofPred_eq] at h1 h2 h
  simp only [Prod.mk.injEq]
  omega

theorem rel_shift {n : ℕ} {p o1 o2 : ℕ × ℕ × ℕ} (h1 : Val n p o1) (h2 : Val n p o2) :
    Rel (shift p o1) (shift p o2) ↔ Rel o1 o2 := by
  obtain ⟨k, i, j⟩ := p
  obtain ⟨a1, b1, c1⟩ := o1
  obtain ⟨a2, b2, c2⟩ := o2
  simp only [Val, Rel, shift] at h1 h2 ⊢
  constructor <;> intro h <;> omega

def par (k : ℕ) (o1 o2 : ℕ × ℕ × ℕ) : ℕ :=
  ((1 - o1.2.1) ⊔ (1 - o2.2.1)) + ((1 - o1.2.2) ⊔ (1 - o2.2.2)) +
    (k ⊔ (o1.2.1 + o1.2.2 + o1.1 - 2) ⊔ (o2.2.1 + o2.2.2 + o2.1 - 2))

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

theorem region (n k : ℕ) (hk : k < 2) (o1 o2 : ℕ × ℕ × ℕ) :
    2 * ((Ix n).filter (fun p => p.1 = k ∧ Val n p o1 ∧ Val n p o2)).card =
      (n - par k o1 o2) * (n - par k o1 o2 + 1) := by
  have e : (Ix n).filter (fun p => p.1 = k ∧ Val n p o1 ∧ Val n p o2) =
      ((range n ×ˢ range n).filter (fun q => ((1 - o1.2.1) ⊔ (1 - o2.2.1)) ≤ q.1 ∧
        ((1 - o1.2.2) ⊔ (1 - o2.2.2)) ≤ q.2 ∧ q.1 + q.2 +
          (k ⊔ (o1.2.1 + o1.2.2 + o1.1 - 2) ⊔ (o2.2.1 + o2.2.2 + o2.1 - 2)) < n)).image
        (fun q => (k, q.1, q.2)) := by
    ext ⟨k', i, j⟩
    obtain ⟨a1, b1, c1⟩ := o1
    obtain ⟨a2, b2, c2⟩ := o2
    simp only [mem_filter, mem_image, mem_Ix, mem_product, mem_range, Prod.exists, Prod.mk.injEq]
    simp only [Val]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl, h3, h4⟩
      refine ⟨i, j, ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨h1, h2⟩, h3⟩, rfl, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_⟩ <;> omega
  rw [e, card_image_of_injective _ (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2), rg_card]
  simp only [par, Nat.sub_sub]

/-- Twice the number of lattice points (a, b) with a + b + m < n. -/
def tw (n m : ℕ) : ℤ := ((n - m : ℕ) : ℤ) * (((n - m : ℕ) : ℤ) + 1)

theorem core (n k : ℕ) (hk : k < 2) (Q : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) :
    2 * ∑ p ∈ (Ix n).filter (fun p => p.1 = k), ∑ q ∈ Q,
        (if Val n p q.1 ∧ Val n p q.2 then (1 : ℤ) else 0) =
      ∑ q ∈ Q, tw n (par k q.1 q.2) := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_boole, filter_filter, tw]
  have := region n k hk q.1 q.2
  exact_mod_cast this

/-! ## The number of admissible triples -/

def iz (p q : ℕ × ℕ × ℕ) : ℤ := if Rel p q then 1 else 0

theorem iz_symm (p q : ℕ × ℕ × ℕ) : iz p q = iz q p := by
  unfold iz
  by_cases h : Rel p q
  · rw [if_pos h, if_pos (rel_symm.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (rel_symm.1 h'))]

theorem split2 {X : Type*} (n : ℕ) (G : ℕ → Finset X) (f : ℕ × ℕ × ℕ → X → ℤ) :
    ∑ p ∈ Ix n, ∑ x ∈ G p.1, f p x =
      ∑ k ∈ range 2, ∑ p ∈ (Ix n).filter (fun p => p.1 = k), ∑ x ∈ G k, f p x := by
  rw [← sum_fiberwise_of_maps_to (s := Ix n) (t := range 2) (g := Prod.fst)
    (fun p hp => mem_range.2 (mem_Ix.1 hp).1)]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro p hp
  rw [(mem_filter.1 hp).2]

theorem core1 (n k : ℕ) (hk : k < 2) (O : Finset (ℕ × ℕ × ℕ)) :
    2 * ∑ p ∈ (Ix n).filter (fun p => p.1 = k), ∑ o ∈ O, (if Val n p o then (1 : ℤ) else 0) =
      ∑ o ∈ O, tw n (par k o o) := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro o _
  rw [sum_boole, filter_filter, tw]
  have := region n k hk o o
  rw [filter_congr (q := fun p => p.1 = k ∧ Val n p o) (fun p _ => by rw [and_self])] at this
  exact_mod_cast this

theorem fib_eval {α : Type*} (Q : Finset α) (h : α → ℕ) (g : ℕ → ℤ) (M : ℕ) (c : ℕ → ℕ)
    (hc : ∀ m < M, (Q.filter (fun q => h q = m)).card = c m) (hM : ∀ q ∈ Q, h q < M) :
    ∑ q ∈ Q, g (h q) = ∑ m ∈ range M, (c m : ℤ) * g m := by
  rw [fib_sum Q h g M hM]
  apply sum_congr rfl; intro m hm
  rw [hc m (mem_range.1 hm)]

theorem s1_0 (n : ℕ) : ∑ o ∈ Off 0, tw n (par 0 o o) = tw n 0 + 9 * tw n 1 + 3 * tw n 2 := by
  rw [fib_eval (Off 0) (fun o => par 0 o o) (tw n) 4 (fun m => [1, 9, 3, 0].getD m 0)
    (by decide) (by decide)]
  simp [sum_range_succ]

theorem s1_1 (n : ℕ) : ∑ o ∈ Off 1, tw n (par 1 o o) = 4 * tw n 1 + 9 * tw n 2 := by
  rw [fib_eval (Off 1) (fun o => par 1 o o) (tw n) 4 (fun m => [0, 4, 9, 0].getD m 0)
    (by decide) (by decide)]
  simp [sum_range_succ]

set_option maxRecDepth 99999 in
theorem s2_0 (n : ℕ) : ∑ q ∈ Off 0 ×ˢ Off 0, tw n (par 0 q.1 q.2) =
    tw n 0 + 45 * tw n 1 + 99 * tw n 2 + 24 * tw n 3 := by
  rw [fib_eval (Off 0 ×ˢ Off 0) (fun q => par 0 q.1 q.2) (tw n) 4
    (fun m => [1, 45, 99, 24].getD m 0) (by decide) (by decide)]
  simp [sum_range_succ]

set_option maxRecDepth 99999 in
theorem s2_1 (n : ℕ) : ∑ q ∈ Off 1 ×ˢ Off 1, tw n (par 1 q.1 q.2) =
    16 * tw n 1 + 99 * tw n 2 + 54 * tw n 3 := by
  rw [fib_eval (Off 1 ×ˢ Off 1) (fun q => par 1 q.1 q.2) (tw n) 4
    (fun m => [0, 16, 99, 54].getD m 0) (by decide) (by decide)]
  simp [sum_range_succ]

theorem s3_0 (n : ℕ) : ∑ q ∈ (Off 0 ×ˢ Off 0).filter (fun q => Rel q.1 q.2), tw n (par 0 q.1 q.2) =
    tw n 0 + 45 * tw n 1 + 57 * tw n 2 := by
  rw [fib_eval ((Off 0 ×ˢ Off 0).filter (fun q => Rel q.1 q.2)) (fun q => par 0 q.1 q.2) (tw n) 4
    (fun m => [1, 45, 57, 0].getD m 0) (by decide) (by decide)]
  simp [sum_range_succ]

theorem s3_1 (n : ℕ) : ∑ q ∈ (Off 1 ×ˢ Off 1).filter (fun q => Rel q.1 q.2), tw n (par 1 q.1 q.2) =
    16 * tw n 1 + 81 * tw n 2 + 6 * tw n 3 := by
  rw [fib_eval ((Off 1 ×ˢ Off 1).filter (fun q => Rel q.1 q.2)) (fun q => par 1 q.1 q.2) (tw n) 4
    (fun m => [0, 16, 81, 6].getD m 0) (by decide) (by decide)]
  simp [sum_range_succ]


theorem I1_eq (n : ℕ) : 2 * ∑ p ∈ Ix n, ∑ q ∈ Ix n, iz p q = tw n 0 + 13 * tw n 1 + 12 * tw n 2 := by
  have h1 : ∀ p ∈ Ix n, ∑ q ∈ Ix n, iz p q =
      ∑ o ∈ Off p.1, (if Val n p o then (1 : ℤ) else 0) := fun p hp => enum hp (fun _ => 1)
  rw [sum_congr rfl h1, split2, mul_sum]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rw [core1 n 0 (by omega), core1 n 1 (by omega), s1_0, s1_1]
  ring

theorem I2_eq (n : ℕ) : 2 * ∑ p ∈ Ix n, (∑ q ∈ Ix n, iz p q) ^ 2 =
    tw n 0 + 61 * tw n 1 + 198 * tw n 2 + 78 * tw n 3 := by
  have h1 : ∀ p ∈ Ix n, (∑ q ∈ Ix n, iz p q) ^ 2 =
      ∑ q ∈ Off p.1 ×ˢ Off p.1, (if Val n p q.1 ∧ Val n p q.2 then (1 : ℤ) else 0) := by
    intro p hp
    have := enum hp (fun _ => 1)
    rw [show ∑ q ∈ Ix n, iz p q = ∑ q ∈ Ix n, (if Rel p q then (1 : ℤ) else 0) from rfl, this,
      sq, sum_mul_sum, ← sum_product']
    apply sum_congr rfl; intro q _
    split_ifs <;> simp_all
  rw [sum_congr rfl h1, split2 n (fun k => Off k ×ˢ Off k), mul_sum]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rw [core n 0 (by omega), core n 1 (by omega), s2_0, s2_1]
  ring

theorem I3_pt {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ Ix n) :
    ∑ q ∈ Ix n, ∑ r ∈ Ix n, iz p q * iz p r * iz q r =
      ∑ q ∈ (Off p.1 ×ˢ Off p.1).filter (fun q => Rel q.1 q.2),
        (if Val n p q.1 ∧ Val n p q.2 then (1 : ℤ) else 0) := by
  have s1 : ∀ q ∈ Ix n, ∑ r ∈ Ix n, iz p q * iz p r * iz q r =
      if Rel p q then ∑ r ∈ Ix n, (if Rel p r then iz q r else 0) else 0 := by
    intro q _
    by_cases h : Rel p q
    · rw [if_pos h]
      apply sum_congr rfl; intro r _
      unfold iz; split_ifs <;> simp
    · rw [if_neg h]
      apply sum_eq_zero; intro r _
      unfold iz; rw [if_neg h]; ring
  rw [sum_congr rfl s1, enum hp (fun q => ∑ r ∈ Ix n, (if Rel p r then iz q r else 0))]
  rw [sum_filter, sum_product]
  apply sum_congr rfl; intro o1 _
  by_cases h1 : Val n p o1
  · rw [if_pos h1, enum hp (fun r => iz (shift p o1) r)]
    apply sum_congr rfl; intro o2 _
    by_cases h2 : Val n p o2
    · simp only [iz, rel_shift h1 h2, h1, h2, and_self, if_true]
    · simp [h2]
  · rw [if_neg h1]
    symm
    apply sum_eq_zero; intro o2 _
    simp [h1]

theorem I3_eq (n : ℕ) : 2 * ∑ p ∈ Ix n, ∑ q ∈ Ix n, ∑ r ∈ Ix n, iz p q * iz p r * iz q r =
    tw n 0 + 61 * tw n 1 + 138 * tw n 2 + 6 * tw n 3 := by
  rw [sum_congr rfl (fun p hp => I3_pt hp),
    split2 n (fun k => (Off k ×ˢ Off k).filter (fun q => Rel q.1 q.2)), mul_sum]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rw [core n 0 (by omega), core n 1 (by omega), s3_0, s3_1]
  ring

theorem V_eq (n : ℕ) : 2 * ((Ix n).card : ℤ) = tw n 0 + tw n 1 := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range 2)
    (fun p hp => mem_range.2 (mem_Ix.1 (mem_coe.1 hp)).1)]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_add, mul_add]
  have e : ∀ k, k < 2 → (Ix n).filter (fun p => p.1 = k) =
      (Ix n).filter (fun p => p.1 = k ∧ Val n p (k, 1, 1) ∧ Val n p (k, 1, 1)) := by
    intro k _
    apply filter_congr
    intro p hp
    rw [mem_Ix] at hp
    simp only [Val]
    constructor
    · intro h; refine ⟨h, ?_, ?_⟩ <;> omega
    · exact And.left
  have h0 := region n 0 (by omega) (0, 1, 1) (0, 1, 1)
  have h1 := region n 1 (by omega) (1, 1, 1) (1, 1, 1)
  rw [← e 0 (by omega)] at h0
  rw [← e 1 (by omega)] at h1
  rw [show par 0 (0, 1, 1) (0, 1, 1) = 0 by rfl] at h0
  rw [show par 1 (1, 1, 1) (1, 1, 1) = 1 by rfl] at h1
  simp only [tw]
  exact_mod_cast congrArg₂ (· + ·) h0 h1

theorem tw_eq (n m : ℕ) (h : m ≤ n + 1) : tw n m = ((n : ℤ) - m) * ((n : ℤ) - m + 1) := by
  unfold tw
  rcases Nat.lt_or_ge n m with h' | h'
  · have : m = n + 1 := by omega
    subst this
    rw [show n - (n + 1) = 0 by omega]; push_cast; ring
  · rw [Nat.cast_sub h']

theorem N_formula (n : ℕ) : 12 * ((triples n).card : ℤ) =
    2 * ((Ix n).card : ℤ) ^ 3 - 3 * ((Ix n).card : ℤ) * (tw n 0 + 13 * tw n 1 + 12 * tw n 2) +
      3 * (tw n 0 + 61 * tw n 1 + 198 * tw n 2 + 78 * tw n 3) -
        (tw n 0 + 61 * tw n 1 + 138 * tw n 2 + 6 * tw n 3) := by
  have h6 := six_count (cells n) Disjoint
    (fun s hs h => (cell_nonempty hs).ne_empty ((disjoint_self_iff_empty _).1 h))
    (fun s t h => h.symm)
  have ht : (triples n).card = (((cells n).powersetCard 3).filter
      (fun X => ∀ s ∈ X, ∀ t ∈ X, s ≠ t → Disjoint s t)).card := by
    show (((cells n).powersetCard 3).filter NoCommonPoint).card = _
    exact congrArg card (filter_congr (fun X _ => Iff.rfl))
  rw [show 12 * ((triples n).card : ℤ) = 2 * ((((cells n) ×ˢ (cells n) ×ˢ (cells n)).filter
      (fun p => Disjoint p.1 p.2.1 ∧ Disjoint p.1 p.2.2 ∧ Disjoint p.2.1 p.2.2)).card : ℤ) by
    rw [ht, h6]; push_cast; ring]
  rw [card_filter]
  push_cast
  simp only [sum_product]
  rw [cells_eq, sum_image (cl_injOn n)]
  have key : ∀ p ∈ Ix n, ∑ x ∈ (Ix n).image cl, ∑ y ∈ (Ix n).image cl,
      (if Disjoint (cl p) x ∧ Disjoint (cl p) y ∧ Disjoint x y then 1 else 0) =
      ∑ q ∈ Ix n, ∑ r ∈ Ix n, ((1 - iz p q) * (1 - iz p r) * (1 - iz q r) : ℤ) := by
    intro p hp
    rw [sum_image (cl_injOn n)]
    apply sum_congr rfl; intro q hq
    rw [sum_image (cl_injOn n)]
    apply sum_congr rfl; intro r hr
    have key : ∀ a b, a ∈ Ix n → b ∈ Ix n → iz a b = if Disjoint (cl a) (cl b) then 0 else 1 := by
      intro a b ha hb
      have ha' := (mem_Ix.1 ha).1
      have hb' := (mem_Ix.1 hb).1
      by_cases h : Disjoint (cl a) (cl b)
      · have h' : ¬ Rel a b := fun hr => (meet_iff ha' hb').2 hr h
        simp [iz, h, h']
      · have h' : Rel a b := (meet_iff ha' hb').1 h
        simp [iz, h, h']
    rw [key p q hp hq, key p r hp hr, key q r hq hr]
    by_cases a1 : Disjoint (cl p) (cl q) <;> by_cases a2 : Disjoint (cl p) (cl r) <;>
      by_cases a3 : Disjoint (cl q) (cl r) <;> simp [a1, a2, a3]
  rw [sum_congr rfl key, expand3 (Ix n) iz iz_symm]
  have q1 := I1_eq n
  have q2 := I2_eq n
  have q3 := I3_eq n
  linear_combination (-3) * ((Ix n).card : ℤ) * q1 + 3 * q2 - q3

/-! ## Rotation-fixed triples -/

def rotI (n : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1, p.2.2, n - 1 - p.1 - p.2.1 - p.2.2)

theorem rot_cl {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ Ix n) :
    (cl p).image (rot n) = cl (rotI n p) := by
  obtain ⟨k, i, j⟩ := p
  rw [mem_Ix] at hp
  simp only at hp
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [cl, rotI, if_true, Nat.sub_zero]
    rw [rot_up (by omega)]
  · simp only [cl, rotI, one_ne_zero, if_false]
    rw [rot_down (by omega)]
    congr 1

theorem ci_count (n k : ℕ) (hk : k < 2) :
    ((Ix n).filter (fun p => p.1 = k ∧ Rel p (rotI n p))).card =
      if n < k + 1 then 0 else if (n - 1 - k) % 3 = 0 then 1 else 3 := by
  split_ifs with h1 h2
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨k', i, j⟩ hp ⟨h', -⟩
    rw [mem_Ix] at hp
    simp only at hp h'
    omega
  · rw [card_eq_one]
    refine ⟨(k, (n - 1 - k) / 3, (n - 1 - k) / 3), ?_⟩
    ext ⟨k', i, j⟩
    simp only [mem_filter, mem_Ix, mem_singleton, Prod.mk.injEq]
    simp only [Rel, rotI]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5, h6⟩
      omega
    · rintro ⟨rfl, rfl, rfl⟩
      omega
  · have inj : Function.Injective (fun d : ℕ × ℕ => (k, (n - 1 - k) / 3 + d.1, (n - 1 - k) / 3 + d.2)) := by
      intro d d' h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    rcases (by omega : (n - 1 - k) % 3 = 1 ∨ (n - 1 - k) % 3 = 2) with h3 | h3
    · have e : (Ix n).filter (fun p => p.1 = k ∧ Rel p (rotI n p)) =
          ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).image
            (fun d : ℕ × ℕ => (k, (n - 1 - k) / 3 + d.1, (n - 1 - k) / 3 + d.2)) := by
        ext ⟨k', i, j⟩
        simp only [mem_filter, mem_Ix, mem_image, mem_insert, mem_singleton,
          Prod.mk.injEq, Prod.exists]
        simp only [Rel, rotI]
        constructor
        · rintro ⟨⟨h4, h5⟩, h6, h7⟩
          refine ⟨i - (n - 1 - k) / 3, j - (n - 1 - k) / 3, ?_, ?_⟩ <;> omega
        · rintro ⟨x, y, h4, h5⟩
          omega
      rw [e, card_image_of_injective _ inj]
      rfl
    · have e : (Ix n).filter (fun p => p.1 = k ∧ Rel p (rotI n p)) =
          ({(0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)).image
            (fun d : ℕ × ℕ => (k, (n - 1 - k) / 3 + d.1, (n - 1 - k) / 3 + d.2)) := by
        ext ⟨k', i, j⟩
        simp only [mem_filter, mem_Ix, mem_image, mem_insert, mem_singleton,
          Prod.mk.injEq, Prod.exists]
        simp only [Rel, rotI]
        constructor
        · rintro ⟨⟨h4, h5⟩, h6, h7⟩
          refine ⟨i - (n - 1 - k) / 3, j - (n - 1 - k) / 3, ?_, ?_⟩ <;> omega
        · rintro ⟨x, y, h4, h5⟩
          omega
      rw [e, card_image_of_injective _ inj]
      rfl

def cellsD (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (cells n).filter (fun t => Disjoint t (t.image (rot n)))

theorem cellsD_card (n : ℕ) : (cellsD n).card + ((Ix n).filter (fun p => p.1 = 0 ∧ Rel p (rotI n p))).card +
    ((Ix n).filter (fun p => p.1 = 1 ∧ Rel p (rotI n p))).card = (Ix n).card := by
  have h1 : (cells n).card = (Ix n).card := by
    rw [cells_eq, card_image_of_injOn (cl_injOn n)]
  have h2 := card_filter_add_card_filter_not (s := cells n) (fun t => Disjoint t (t.image (rot n)))
  have h3 : ((cells n).filter (fun t => ¬ Disjoint t (t.image (rot n)))).card =
      ((Ix n).filter (fun p => Rel p (rotI n p))).card := by
    rw [cells_eq, filter_image, card_image_of_injOn (fun p hp q hq h =>
      cl_injOn n (mem_filter.1 hp).1 (mem_filter.1 hq).1 h)]
    congr 1
    apply filter_congr
    intro p hp
    rw [rot_cl hp]
    exact meet_iff (mem_Ix.1 hp).1 (mem_Ix.1 hp).1
  have h4 := card_eq_sum_card_fiberwise (s := (Ix n).filter (fun p => Rel p (rotI n p)))
    (t := range 2) (f := Prod.fst) (fun p hp => mem_range.2 (mem_Ix.1 (mem_filter.1 (mem_coe.1 hp)).1).1)
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, filter_filter] at h4
  rw [cellsD]
  simp only [and_comm] at h4
  omega

theorem fixed_eq (n : ℕ) : (triples n).filter (fun X => rotSet n X = X) =
    ((cellsD n).image (fun t => ({t, t.image (rot n), (t.image (rot n)).image (rot n)} :
      Finset (Finset (ℕ × ℕ))))).filter (fun Y => Y.card = 3) := by
  ext X
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hX, hfix⟩
    obtain ⟨hsub, hcard, hncs⟩ := mem_triples.1 hX
    have hex : ∃ t ∈ X, t.image (rot n) ≠ t := by
      by_contra hno
      push Not at hno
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
    refine ⟨⟨t, mem_filter.2 ⟨hsub ht, hncs t ht _ (hg t ht) (Ne.symm hgt)⟩, heq⟩, hcard⟩
  · rintro ⟨⟨t, ht, rfl⟩, hc⟩
    obtain ⟨htc, d1⟩ := mem_filter.1 ht
    have d2 := rot_disj htc (rot_mem htc) d1
    have d3 : Disjoint ((t.image (rot n)).image (rot n)) t := by
      have := rot_disj (rot_mem htc) (rot_mem (rot_mem htc)) d2
      rwa [rot3_cell htc] at this
    refine ⟨mem_triples.2 ⟨?_, hc, ?_⟩, ?_⟩
    · intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact htc
      · exact rot_mem htc
      · exact rot_mem (rot_mem htc)
    · intro s hs s' hs' hne
      simp only [mem_insert, mem_singleton] at hs hs'
      rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact d1 | exact d1.symm | exact d2 | exact d2.symm | exact d3 | exact d3.symm
    · simp only [rotSet, image_insert, image_singleton, rot3_cell htc]
      ext s; simp only [mem_insert, mem_singleton]; tauto

theorem a_formula (n : ℕ) : 9 * a n = 3 * (triples n).card + 2 * (cellsD n).card := by
  obtain ⟨hT1, hT2⟩ := orb_lemma (triples n) (rotSet n)
    (fun X hX => rotSet_mem hX) (fun X hX => rotSet3 (mem_triples.1 hX).1)
  obtain ⟨hC1, -⟩ := orb_lemma (cellsD n) (fun t => t.image (rot n))
    (fun t ht => mem_filter.2 ⟨rot_mem (mem_filter.1 ht).1,
      rot_disj (mem_filter.1 ht).1 (rot_mem (mem_filter.1 ht).1) (mem_filter.1 ht).2⟩)
    (fun t ht => rot3_cell (mem_filter.1 ht).1)
  have ha : a n = ((triples n).image
      (fun x => ({x, rotSet n x, rotSet n (rotSet n x)} :
        Finset (Finset (Finset (ℕ × ℕ)))))).card := rfl
  have hF := congrArg card (fixed_eq n)
  have h0 : ((cellsD n).filter (fun t => t.image (rot n) = t)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht hfix
    obtain ⟨htc, hd⟩ := mem_filter.1 ht
    rw [hfix] at hd
    exact (cell_nonempty htc).ne_empty ((disjoint_self_iff_empty _).1 hd)
  rw [← ha] at hT2
  rw [h0, zero_add] at hC1
  omega

/-! ## Closed form and generating function -/

/-- The closed form of 36 a(n) for n ≥ 2. -/
def cf (n : ℕ) : ℤ := 2 * (n : ℤ) ^ 6 - 78 * (n : ℤ) ^ 4 + 144 * (n : ℤ) ^ 3 + 744 * (n : ℤ) ^ 2 -
  2628 * (n : ℤ) + 2280 - (if n % 3 = 0 then 48 else 32)

theorem a_closed (m : ℕ) : 36 * (a (m + 2) : ℤ) = cf (m + 2) := by
  have hA := a_formula (m + 2)
  have hN := N_formula (m + 2)
  have hV := V_eq (m + 2)
  have hD := cellsD_card (m + 2)
  have hc0 := ci_count (m + 2) 0 (by omega)
  have hc1 := ci_count (m + 2) 1 (by omega)
  rw [if_neg (by omega)] at hc0 hc1
  have t0 := tw_eq (m + 2) 0 (by omega)
  have t1 := tw_eq (m + 2) 1 (by omega)
  have t2 := tw_eq (m + 2) 2 (by omega)
  have t3 := tw_eq (m + 2) 3 (by omega)
  simp only [t0, t1, t2, t3] at hN hV
  push_cast at hN hV
  have hV' : ((Ix (m + 2)).card : ℤ) = ((m : ℤ) + 2) ^ 2 := by linarith
  rw [hV'] at hN
  have hA' : 9 * (a (m + 2) : ℤ) = 3 * ((triples (m + 2)).card : ℤ) + 2 * ((cellsD (m + 2)).card : ℤ) := by
    exact_mod_cast hA
  have hD' := congrArg (Nat.cast : ℕ → ℤ) hD
  push_cast at hD'
  rw [hV'] at hD'
  unfold cf
  push_cast
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;>
    split_ifs at hc0 hc1 <;> try omega
  all_goals
    rw [hc0, hc1] at hD'
    split_ifs <;> try omega
    push_cast at hD'
    linear_combination 4 * hA' + hN + 8 * hD'

theorem psi (m k r : ℕ) (h : m % 3 = r) : (m + k) % 3 = (r + k) % 3 := by
  omega

theorem cf_rec (m : ℕ) : cf (m + 10) - 6 * cf (m + 9) + 15 * cf (m + 8) - 21 * cf (m + 7) +
    21 * cf (m + 6) - 21 * cf (m + 5) + 21 * cf (m + 4) - 15 * cf (m + 3) + 6 * cf (m + 2) -
    cf (m + 1) = 0 := by
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  simp only [cf]
  rcases h with h | h | h <;> simp only [psi m _ _ h] <;> norm_num <;> ring

theorem a_small (n : ℕ) (h : n < 2) : a n = 0 := by
  have hc : (cells n).card < 3 := by
    rw [cells_eq]
    refine lt_of_le_of_lt card_image_le ?_
    interval_cases n <;> decide
  simp [a, triples, powersetCard_eq_empty.2 hc]

theorem a_val (m v : ℕ) (h : cf (m + 2) = 36 * (v : ℤ)) : a (m + 2) = v := by
  have := a_closed m
  rw [h] at this
  omega

open PowerSeries

theorem coeff_term (b : ℕ → ℤ) (c : ℤ) (j n : ℕ) :
    coeff n (PowerSeries.mk b * (C c * X ^ j)) = if j ≤ n then b (n - j) * c else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  split_ifs
  · rw [coeff_mul_C, coeff_mk]
  · rfl

theorem gf_b : PowerSeries.mk (fun n => (a (n + 2) : ℤ)) * (C (1 : ℤ) * X ^ 0 +
    C (-6 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 + C (-21 : ℤ) * X ^ 3 + C (21 : ℤ) * X ^ 4 +
    C (-21 : ℤ) * X ^ 5 + C (21 : ℤ) * X ^ 6 + C (-15 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 +
    C (-1 : ℤ) * X ^ 9) = C (0 : ℤ) * X ^ 0 + C (2 : ℤ) * X ^ 1 + C (18 : ℤ) * X ^ 2 +
    C (78 : ℤ) * X ^ 3 + C (56 : ℤ) * X ^ 4 + C (6 : ℤ) * X ^ 5 + C (-42 : ℤ) * X ^ 6 +
    C (-10 : ℤ) * X ^ 7 + C (12 : ℤ) * X ^ 8 := by
  have v : ∀ k < 9, a (k + 2) = [0, 2, 30, 228, 1016, 3270, 8538, 19304, 39288].getD k 0 := by
    intro k hk
    interval_cases k <;> exact a_val _ _ (by decide)
  ext n
  simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
  rcases lt_or_ge n 9 with h | h
  · interval_cases n <;> simp [v]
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
    have hr := cf_rec (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hr
    simp only [Nat.reduceLeDiff, if_true, Nat.reduceSubDiff, Nat.add_assoc, Nat.reduceAdd,
      Nat.reduceEqDiff, if_false, Nat.sub_zero, zero_le]
    apply mul_left_cancel₀ (show (36 : ℤ) ≠ 0 by norm_num)
    linear_combination h9 - 6 * h8 + 15 * h7 - 21 * h6 + 21 * h5 - 21 * h4 + 21 * h3 -
      15 * h2 + 6 * h1 - h0 + hr

theorem main_proof : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 + X + X ^ 2) * (1 - X) ^ 7) =
      2 * X ^ 3 * (1 + 9 * X + 39 * X ^ 2 + 28 * X ^ 3 + 3 * X ^ 4 - 21 * X ^ 5 - 5 * X ^ 6 +
        6 * X ^ 7) := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) =
      X ^ 2 * PowerSeries.mk (fun n => (a (n + 2) : ℤ)) := by
    ext n
    rw [coeff_X_pow_mul', coeff_mk]
    split_ifs with h
    · rw [coeff_mk, Nat.sub_add_cancel h]
    · rw [a_small n (by omega)]; rfl
  have e2 : ((1 + X + X ^ 2) * (1 - X) ^ 7 : PowerSeries ℤ) = C (1 : ℤ) * X ^ 0 +
      C (-6 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 + C (-21 : ℤ) * X ^ 3 + C (21 : ℤ) * X ^ 4 +
      C (-21 : ℤ) * X ^ 5 + C (21 : ℤ) * X ^ 6 + C (-15 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 +
      C (-1 : ℤ) * X ^ 9 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [e1, e2, mul_assoc, gf_b]
  simp only [map_ofNat, map_one, map_neg, map_zero]
  ring

end OMA.P397732

theorem OMA.solution : type_of% @OMA.S_oeis_a397732.main := OMA.P397732.main_proof
