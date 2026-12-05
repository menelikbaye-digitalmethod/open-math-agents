import OMAReductions.R_oeis_a113547_R1

/-!
# A113547: set partitions of `{1, …, n}` with maximin `4`

Step `oeis-a113547.R1.H2`: `T(n,4) = 2^(n-4) + 3^(n-3) + 4^(n-4)` for `n ≥ 4`.

In a partition with maximin `4`, every block has least element at most `4`, and `4` is the least
element of a block. In the encoding by restricted growth functions, these partitions are the lists
`p ++ t` with `p` a prefix of length 4 whose last entry is new, and every entry of `t` among
those of `p`:
* `p = 1,1,1,2` (block minima `{1, 4}`), `t ∈ {1,2}*`: `2^(n-4)` lists;
* `p = 1,2,1,3`, `1,2,2,3`, `1,1,2,3` (minima `{1,2,4}`, `{1,2,4}`, `{1,3,4}`), `t ∈ {1,2,3}*`:
  `3 · 3^(n-4)` lists;
* `p = 1,2,3,4` (minima `{1,2,3,4}`), `t ∈ {1,2,3,4}*`: `4^(n-4)` lists.

The proof shows this characterization (`shape` and `form`) and counts the five families.
-/

namespace OMA.Proof_oeis_a113547_R1_H2

open OMA.S_oeis_a113547

theorem le_fmax {L : List ℕ} {x : ℕ} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem fmax_le {L : List ℕ} {B : ℕ} (h : ∀ x ∈ L, x ≤ B) : L.foldr max 0 ≤ B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem fmax_mem (L : List ℕ) : L.foldr max 0 = 0 ∨ L.foldr max 0 ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases le_total a (L.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases ih with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · rw [max_eq_left h]
      exact Or.inr List.mem_cons_self

theorem maximin_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, l.idxOf x + 1 ≤ B) : maximin l ≤ B := by
  unfold maximin
  apply fmax_le
  intro y hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  apply h
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem le_maximin {l : List ℕ} {x : ℕ} (hx : x ∈ l) : l.idxOf x + 1 ≤ maximin l := by
  unfold maximin
  apply le_fmax
  simp only [List.mem_map, List.mem_range]
  refine ⟨l.idxOf x, List.idxOf_lt_length_of_mem hx, ?_⟩
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]

theorem maximin_attained {l : List ℕ} (h : maximin l ≠ 0) :
    ∃ x ∈ l, l.idxOf x + 1 = maximin l := by
  unfold maximin at h ⊢
  rcases fmax_mem ((List.range l.length).map fun i => l.idxOf (l.getD i 0) + 1) with h0 | hm
  · exact absurd h0 h
  · simp only [List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, e⟩ := hm
    refine ⟨l.getD i 0, ?_, e⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

theorem mem_rgfs {n : ℕ} {l : List ℕ} :
    l ∈ rgfs n ↔ l.length = n ∧ (∀ x ∈ l, x ≤ n) ∧ IsRGF l := by
  unfold rgfs
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hR⟩
    refine ⟨by simp, ?_, hR⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := Fintype.mem_piFinset.mp hf i
    simp only [Finset.mem_range] at this
    omega
  · rintro ⟨hlen, hle, hR⟩
    subst hlen
    refine ⟨⟨fun i => l[i.1], ?_, List.ofFn_getElem⟩, hR⟩
    rw [Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_range]
    have := hle _ (List.getElem_mem i.isLt)
    omega

theorem idx3 (a b c x : ℕ) (t : List ℕ) :
    (a :: b :: c :: t).idxOf x =
      if a = x then 0 else if b = x then 1 else if c = x then 2 else t.idxOf x + 3 := by
  simp only [List.idxOf_cons, beq_iff_eq, Bool.cond_eq_ite]
  split_ifs <;> simp_all

theorem idx4 (a b c d x : ℕ) (t : List ℕ) :
    (a :: b :: c :: d :: t).idxOf x =
      if a = x then 0 else if b = x then 1 else if c = x then 2 else if d = x then 3
      else t.idxOf x + 4 := by
  simp only [List.idxOf_cons, beq_iff_eq, Bool.cond_eq_ite]
  split_ifs <;> simp_all

/-- The lists `p ++ t` with every entry of `t` in `A`. -/
def Fam (p : List ℕ) (A : Finset ℕ) (k : ℕ) : Finset (List ℕ) :=
  (Fintype.piFinset fun _ : Fin k => A).image fun f => p ++ List.ofFn f

theorem card_Fam (p : List ℕ) (A : Finset ℕ) (k : ℕ) : (Fam p A k).card = A.card ^ k := by
  rw [Fam, Finset.card_image_of_injective _
    (fun f g h => List.ofFn_injective (List.append_cancel_left h)), Fintype.card_piFinset]
  simp

theorem mem_Fam {p : List ℕ} {A : Finset ℕ} {k : ℕ} {l : List ℕ} :
    l ∈ Fam p A k ↔ ∃ t : List ℕ, t.length = k ∧ l = p ++ t ∧ ∀ x ∈ t, x ∈ A := by
  rw [Fam, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨List.ofFn f, by simp, rfl, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Fintype.mem_piFinset.mp hf i
  · rintro ⟨t, rfl, rfl, ht⟩
    refine ⟨fun i => t[i.1], ?_, by rw [List.ofFn_getElem]⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact ht _ (List.getElem_mem i.isLt)

theorem take_four (a b c d : ℕ) (t : List ℕ) (j : ℕ) :
    (a :: b :: c :: d :: t).take (j + 4) = a :: b :: c :: d :: t.take j := by
  simp [List.take_succ_cons]

theorem shape {n : ℕ} {l : List ℕ} (hn : 4 ≤ n) (hl : l ∈ rgfs n) (hm : maximin l = 4) :
    ∃ t : List ℕ, t.length = n - 4 ∧
      ((l = [1, 1, 1, 2] ++ t ∧ ∀ x ∈ t, x ∈ ({1, 2} : Finset ℕ)) ∨
       (l = [1, 2, 1, 3] ++ t ∧ ∀ x ∈ t, x ∈ ({1, 2, 3} : Finset ℕ)) ∨
       (l = [1, 2, 2, 3] ++ t ∧ ∀ x ∈ t, x ∈ ({1, 2, 3} : Finset ℕ)) ∨
       (l = [1, 1, 2, 3] ++ t ∧ ∀ x ∈ t, x ∈ ({1, 2, 3} : Finset ℕ)) ∨
       (l = [1, 2, 3, 4] ++ t ∧ ∀ x ∈ t, x ∈ ({1, 2, 3, 4} : Finset ℕ))) := by
  obtain ⟨hlen, -, hR⟩ := mem_rgfs.mp hl
  obtain ⟨a, b, c, d, t, rfl⟩ : ∃ a b c d t, l = a :: b :: c :: d :: t := by
    match l, hlen with
    | a :: b :: c :: d :: t, _ => exact ⟨a, b, c, d, t, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h => simp at h; omega
  have h0 := hR ⟨0, by simp⟩
  have h1 := hR ⟨1, by simp⟩
  have h2 := hR ⟨2, by simp⟩
  have h3 := hR ⟨3, by simp⟩
  simp only [Fin.getElem_fin, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
    List.take_zero, List.take_succ_cons, List.foldr_cons, List.foldr_nil] at h0 h1 h2 h3
  have hall : ∀ x ∈ a :: b :: c :: d :: t, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x hx
    have h := le_maximin hx
    rw [hm, idx4] at h
    by_contra hne
    simp only [not_or] at hne
    rw [if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2.1), if_neg (Ne.symm hne.2.2.1),
      if_neg (Ne.symm hne.2.2.2)] at h
    omega
  obtain ⟨x, hx, hx4⟩ := maximin_attained (by omega : maximin (a :: b :: c :: d :: t) ≠ 0)
  rw [hm, idx4] at hx4
  have hd : d = x ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x := by
    by_cases e1 : a = x
    · rw [if_pos e1] at hx4; omega
    by_cases e2 : b = x
    · rw [if_neg e1, if_pos e2] at hx4; omega
    by_cases e3 : c = x
    · rw [if_neg e1, if_neg e2, if_pos e3] at hx4; omega
    by_cases e4 : d = x
    · exact ⟨e4, e1, e2, e3⟩
    · rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4] at hx4; omega
  obtain ⟨rfl, had, hbd, hcd⟩ := hd
  have hlen' : t.length = n - 4 := by simp at hlen; omega
  have ht : ∀ x ∈ t, x = a ∨ x = b ∨ x = c ∨ x = d := fun x hx => hall x (by simp [hx])
  refine ⟨t, hlen', ?_⟩
  simp only [max_def] at h0 h1 h2 h3
  have ha : a = 1 := by omega
  subst ha
  have hb : b = 1 ∨ b = 2 := by split_ifs at h1 <;> omega
  rcases hb with rfl | rfl
  · have hc : c = 1 ∨ c = 2 := by split_ifs at h2 <;> omega
    rcases hc with rfl | rfl
    · have : d = 2 := by split_ifs at h3 <;> omega
      subst this
      exact Or.inl ⟨rfl, fun x hx => by have := ht x hx; simp; omega⟩
    · have : d = 3 := by split_ifs at h3 <;> omega
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun x hx => by have := ht x hx; simp; omega⟩)))
  · have hc : c = 1 ∨ c = 2 ∨ c = 3 := by split_ifs at h2 <;> omega
    rcases hc with rfl | rfl | rfl
    · have : d = 3 := by split_ifs at h3 <;> omega
      subst this
      exact Or.inr (Or.inl ⟨rfl, fun x hx => by have := ht x hx; simp; omega⟩)
    · have : d = 3 := by split_ifs at h3 <;> omega
      subst this
      exact Or.inr (Or.inr (Or.inl ⟨rfl, fun x hx => by have := ht x hx; simp; omega⟩))
    · have : d = 4 := by split_ifs at h3 <;> omega
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fun x hx => by have := ht x hx; simp; omega⟩)))

/-- A list `a, b, c, d, t` with an RGF prefix, a new last prefix entry, and `t` drawn from the
prefix is an RGF of length `n` with maximin `4`. -/
theorem form {n : ℕ} (a b c d : ℕ) (t : List ℕ) (hlen : t.length = n - 4) (hn : 4 ≤ n)
    (h0 : 1 ≤ a ∧ a ≤ 1) (h1 : 1 ≤ b ∧ b ≤ a + 1) (h2 : 1 ≤ c ∧ c ≤ max a b + 1)
    (h3 : 1 ≤ d ∧ d ≤ max a (max b c) + 1) (hsmall : a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4)
    (hnew : a ≠ d ∧ b ≠ d ∧ c ≠ d)
    (ht : ∀ x ∈ t, x = a ∨ x = b ∨ x = c ∨ x = d) :
    (a :: b :: c :: d :: t) ∈ rgfs n ∧ maximin (a :: b :: c :: d :: t) = 4 := by
  have hval : ∀ x ∈ (a :: b :: c :: d :: t), x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact ht x hx
  refine ⟨mem_rgfs.mpr ⟨by simp; omega, fun x hx => by have := hval x hx; omega, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    simp only [Fin.getElem_fin]
    have hmem := hval _ (List.getElem_mem hi)
    by_cases hi4 : i < 4
    · interval_cases i <;>
        first | simpa using h0 | simpa using h1 | simpa using h2 | simpa using h3
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      rw [take_four]
      have ea : a ≤ (a :: b :: c :: d :: t.take j).foldr max 0 := le_fmax (by simp)
      have eb : b ≤ (a :: b :: c :: d :: t.take j).foldr max 0 := le_fmax (by simp)
      have ec : c ≤ (a :: b :: c :: d :: t.take j).foldr max 0 := le_fmax (by simp)
      have ed : d ≤ (a :: b :: c :: d :: t.take j).foldr max 0 := le_fmax (by simp)
      refine ⟨?_, ?_⟩
      · rcases hmem with h | h | h | h <;> rw [h] <;> omega
      · rcases hmem with h | h | h | h <;> rw [h] <;> omega
  · apply le_antisymm
    · apply maximin_le
      intro x hx
      rw [idx4]
      rcases hval x hx with rfl | rfl | rfl | rfl <;> split_ifs <;> omega
    · have := le_maximin (l := a :: b :: c :: d :: t) (x := d) (by simp)
      rw [idx4, if_neg hnew.1, if_neg hnew.2.1, if_neg hnew.2.2, if_pos rfl] at this
      exact this

theorem filter_eq (n : ℕ) (hn : 4 ≤ n) :
    (rgfs n).filter (fun l => maximin l = 4) =
      Fam [1, 1, 1, 2] {1, 2} (n - 4) ∪ (Fam [1, 2, 1, 3] {1, 2, 3} (n - 4) ∪
        (Fam [1, 2, 2, 3] {1, 2, 3} (n - 4) ∪ (Fam [1, 1, 2, 3] {1, 2, 3} (n - 4) ∪
          Fam [1, 2, 3, 4] {1, 2, 3, 4} (n - 4)))) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_union, mem_Fam]
  constructor
  · rintro ⟨hl, hm⟩
    obtain ⟨t, ht, h⟩ := shape hn hl hm
    rcases h with h | h | h | h | h
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr (Or.inl ⟨t, ht, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, h⟩)))
  · rintro (⟨t, ht, rfl, h⟩ | ⟨t, ht, rfl, h⟩ | ⟨t, ht, rfl, h⟩ | ⟨t, ht, rfl, h⟩ |
      ⟨t, ht, rfl, h⟩)
    · exact form 1 1 1 2 t ht hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
        (fun x hx => by have := h x hx; simp at this; omega)
    · exact form 1 2 1 3 t ht hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
        (fun x hx => by have := h x hx; simp at this; omega)
    · exact form 1 2 2 3 t ht hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
        (fun x hx => by have := h x hx; simp at this; omega)
    · exact form 1 1 2 3 t ht hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
        (fun x hx => by have := h x hx; simp at this; omega)
    · exact form 1 2 3 4 t ht hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
        (fun x hx => by have := h x hx; simp at this; omega)

theorem disj_pre {p q : List ℕ} {A B : Finset ℕ} {k : ℕ} (hpq : p.length = q.length) (hne : p ≠ q) :
    Disjoint (Fam p A k) (Fam q B k) := by
  rw [Finset.disjoint_left]
  intro l hA hB
  obtain ⟨t, -, rfl, -⟩ := mem_Fam.mp hA
  obtain ⟨t', -, e, -⟩ := mem_Fam.mp hB
  exact hne (List.append_inj e hpq).1

theorem main_proof : OMA.R_oeis_a113547_R1.H2 := by
  intro n hn
  unfold T
  rw [filter_eq n hn]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · simp only [card_Fam]
    have h3 : n - 3 = (n - 4) + 1 := by omega
    rw [h3, pow_succ]
    simp
    ring
  all_goals
    first
    | exact disj_pre rfl (by decide)
    | (simp only [Finset.disjoint_union_right]
       refine ⟨?_, ?_⟩ <;> try refine ⟨?_, ?_⟩ <;> try refine ⟨?_, ?_⟩
       all_goals exact disj_pre rfl (by decide))

end OMA.Proof_oeis_a113547_R1_H2

theorem OMA.solution : OMA.R_oeis_a113547_R1.H2 := OMA.Proof_oeis_a113547_R1_H2.main_proof
