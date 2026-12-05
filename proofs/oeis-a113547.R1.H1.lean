import OMAReductions.R_oeis_a113547_R1

/-!
# A113547: set partitions of `{1, …, n}` with maximin `3`

Step `oeis-a113547.R1.H1`: `T(n,3) = 2^(n-3) + 3^(n-3)` for `n ≥ 3`.

In a partition with maximin `3`, every block has least element at most `3`, and `3` is the least
element of a block. So the set of block minima is `{1, 3}` or `{1, 2, 3}`. In the encoding by
restricted growth functions, these partitions are exactly the lists
* `1, 1, 2, t₄, …, tₙ` with every `tᵢ ∈ {1, 2}`: `2^(n-3)` of them;
* `1, 2, 3, t₄, …, tₙ` with every `tᵢ ∈ {1, 2, 3}`: `3^(n-3)` of them.

The proof shows this characterization (`shape` and `form_A`, `form_B`) and counts the two
families.
-/

namespace OMA.Proof_oeis_a113547_R1_H1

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

theorem shape {n : ℕ} {l : List ℕ} (hn : 3 ≤ n) (hl : l ∈ rgfs n) (hm : maximin l = 3) :
    ∃ t : List ℕ, t.length = n - 3 ∧ ((l = 1 :: 1 :: 2 :: t ∧ ∀ x ∈ t, x = 1 ∨ x = 2) ∨
      (l = 1 :: 2 :: 3 :: t ∧ ∀ x ∈ t, x = 1 ∨ x = 2 ∨ x = 3)) := by
  obtain ⟨hlen, -, hR⟩ := mem_rgfs.mp hl
  obtain ⟨a, b, c, t, rfl⟩ : ∃ a b c t, l = a :: b :: c :: t := by
    match l, hlen with
    | a :: b :: c :: t, _ => exact ⟨a, b, c, t, rfl⟩
    | [], h | [_], h | [_, _], h => simp at h; omega
  have h0 := hR ⟨0, by simp⟩
  have h1 := hR ⟨1, by simp⟩
  have h2 := hR ⟨2, by simp⟩
  simp only [Fin.getElem_fin, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
    List.take_zero, List.take_succ_cons, List.foldr_cons, List.foldr_nil] at h0 h1 h2
  have hall : ∀ x ∈ a :: b :: c :: t, x = a ∨ x = b ∨ x = c := by
    intro x hx
    have h := le_maximin hx
    rw [hm, idx3] at h
    by_contra hne
    simp only [not_or] at hne
    rw [if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2.1), if_neg (Ne.symm hne.2.2)] at h
    omega
  obtain ⟨x, hx, hx3⟩ := maximin_attained (by omega : maximin (a :: b :: c :: t) ≠ 0)
  rw [hm, idx3] at hx3
  have hc : c = x ∧ a ≠ x ∧ b ≠ x := by
    by_cases e1 : a = x
    · rw [if_pos e1] at hx3; omega
    by_cases e2 : b = x
    · rw [if_neg e1, if_pos e2] at hx3; omega
    by_cases e3 : c = x
    · exact ⟨e3, e1, e2⟩
    · rw [if_neg e1, if_neg e2, if_neg e3] at hx3; omega
  obtain ⟨rfl, hac, hbc⟩ := hc
  have hlen' : t.length = n - 3 := by simp at hlen; omega
  have ha : a = 1 := by omega
  subst ha
  have hb : b = 1 ∨ b = 2 := by
    rcases h1 with ⟨h1a, h1b⟩
    simp only [max_eq_left (Nat.zero_le 1)] at h1b
    omega
  rcases hb with rfl | rfl
  · have hc2 : c = 2 := by
      rcases h2 with ⟨h2a, h2b⟩
      simp at h2b
      omega
    subst hc2
    refine ⟨t, hlen', Or.inl ⟨rfl, fun x hx => ?_⟩⟩
    have := hall x (by simp [hx])
    omega
  · have hc3 : c = 3 := by
      rcases h2 with ⟨h2a, h2b⟩
      simp at h2b
      omega
    subst hc3
    refine ⟨t, hlen', Or.inr ⟨rfl, fun x hx => ?_⟩⟩
    have := hall x (by simp [hx])
    omega

theorem take_three (a b c : ℕ) (t : List ℕ) (j : ℕ) :
    (a :: b :: c :: t).take (j + 3) = a :: b :: c :: t.take j := by
  simp [List.take_succ_cons]

theorem form_A {n : ℕ} (t : List ℕ) (hlen : t.length = n - 3) (hn : 3 ≤ n)
    (ht : ∀ x ∈ t, x = 1 ∨ x = 2) :
    (1 :: 1 :: 2 :: t) ∈ rgfs n ∧ maximin (1 :: 1 :: 2 :: t) = 3 := by
  have hval : ∀ x ∈ (1 :: 1 :: 2 :: t), x = 1 ∨ x = 2 := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · left; rfl
    · left; rfl
    · right; rfl
    · exact ht x hx
  refine ⟨mem_rgfs.mpr ⟨by simp; omega, fun x hx => by have := hval x hx; omega, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    simp only [Fin.getElem_fin]
    have hmem := hval _ (List.getElem_mem hi)
    refine ⟨by omega, ?_⟩
    by_cases hi3 : i < 3
    · interval_cases i <;> simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      rw [take_three]
      have : 2 ≤ (1 :: 1 :: 2 :: t.take j).foldr max 0 := le_fmax (by simp)
      omega
  · apply le_antisymm
    · apply maximin_le
      intro x hx
      rw [idx3]
      rcases hval x hx with rfl | rfl <;> simp
    · have := le_maximin (l := 1 :: 1 :: 2 :: t) (x := 2) (by simp)
      rw [idx3] at this
      simpa using this

theorem form_B {n : ℕ} (t : List ℕ) (hlen : t.length = n - 3) (hn : 3 ≤ n)
    (ht : ∀ x ∈ t, x = 1 ∨ x = 2 ∨ x = 3) :
    (1 :: 2 :: 3 :: t) ∈ rgfs n ∧ maximin (1 :: 2 :: 3 :: t) = 3 := by
  have hval : ∀ x ∈ (1 :: 2 :: 3 :: t), x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · exact ht x hx
  refine ⟨mem_rgfs.mpr ⟨by simp; omega, fun x hx => by have := hval x hx; omega, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    simp only [Fin.getElem_fin]
    have hmem := hval _ (List.getElem_mem hi)
    refine ⟨by omega, ?_⟩
    by_cases hi3 : i < 3
    · interval_cases i <;> simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      rw [take_three]
      have : 3 ≤ (1 :: 2 :: 3 :: t.take j).foldr max 0 := le_fmax (by simp)
      omega
  · apply le_antisymm
    · apply maximin_le
      intro x hx
      rw [idx3]
      rcases hval x hx with rfl | rfl | rfl <;> simp
    · have := le_maximin (l := 1 :: 2 :: 3 :: t) (x := 3) (by simp)
      rw [idx3] at this
      simpa using this

/-- Lists `1, 1, 2, t` with every entry of `t` in `{1, 2}`. -/
def SA (k : ℕ) : Finset (List ℕ) :=
  (Fintype.piFinset fun _ : Fin k => ({1, 2} : Finset ℕ)).image fun f => 1 :: 1 :: 2 :: List.ofFn f

/-- Lists `1, 2, 3, t` with every entry of `t` in `{1, 2, 3}`. -/
def SB (k : ℕ) : Finset (List ℕ) :=
  (Fintype.piFinset fun _ : Fin k => ({1, 2, 3} : Finset ℕ)).image
    fun f => 1 :: 2 :: 3 :: List.ofFn f

theorem card_SA (k : ℕ) : (SA k).card = 2 ^ k := by
  rw [SA, Finset.card_image_of_injective _ (fun f g h => List.ofFn_injective (by simpa using h)),
    Fintype.card_piFinset]
  simp

theorem card_SB (k : ℕ) : (SB k).card = 3 ^ k := by
  rw [SB, Finset.card_image_of_injective _ (fun f g h => List.ofFn_injective (by simpa using h)),
    Fintype.card_piFinset]
  simp

theorem mem_SA {k : ℕ} {l : List ℕ} :
    l ∈ SA k ↔ ∃ t : List ℕ, t.length = k ∧ l = 1 :: 1 :: 2 :: t ∧ ∀ x ∈ t, x = 1 ∨ x = 2 := by
  rw [SA, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨List.ofFn f, by simp, rfl, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := Fintype.mem_piFinset.mp hf i
    simpa using this
  · rintro ⟨t, rfl, rfl, ht⟩
    refine ⟨fun i => t[i.1], ?_, by rw [List.ofFn_getElem]⟩
    rw [Fintype.mem_piFinset]
    intro i
    have := ht _ (List.getElem_mem i.isLt)
    simpa using this

theorem mem_SB {k : ℕ} {l : List ℕ} :
    l ∈ SB k ↔ ∃ t : List ℕ, t.length = k ∧ l = 1 :: 2 :: 3 :: t ∧
      ∀ x ∈ t, x = 1 ∨ x = 2 ∨ x = 3 := by
  rw [SB, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨List.ofFn f, by simp, rfl, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := Fintype.mem_piFinset.mp hf i
    simpa using this
  · rintro ⟨t, rfl, rfl, ht⟩
    refine ⟨fun i => t[i.1], ?_, by rw [List.ofFn_getElem]⟩
    rw [Fintype.mem_piFinset]
    intro i
    have := ht _ (List.getElem_mem i.isLt)
    simpa using this

theorem filter_eq (n : ℕ) (hn : 3 ≤ n) :
    (rgfs n).filter (fun l => maximin l = 3) = SA (n - 3) ∪ SB (n - 3) := by
  ext l
  rw [Finset.mem_filter, Finset.mem_union, mem_SA, mem_SB]
  constructor
  · rintro ⟨hl, hm⟩
    obtain ⟨t, ht, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ := shape hn hl hm
    · exact Or.inl ⟨t, ht, rfl, h⟩
    · exact Or.inr ⟨t, ht, rfl, h⟩
  · rintro (⟨t, ht, rfl, h⟩ | ⟨t, ht, rfl, h⟩)
    · exact form_A t ht hn h
    · exact form_B t ht hn h

theorem disj (k : ℕ) : Disjoint (SA k) (SB k) := by
  rw [Finset.disjoint_left]
  intro l hA hB
  obtain ⟨t, -, rfl, -⟩ := mem_SA.mp hA
  obtain ⟨t', -, e, -⟩ := mem_SB.mp hB
  simp at e

theorem main_proof : OMA.R_oeis_a113547_R1.H1 := by
  intro n hn
  unfold T
  rw [filter_eq n hn, Finset.card_union_of_disjoint (disj _), card_SA, card_SB]
  rfl

end OMA.Proof_oeis_a113547_R1_H1

theorem OMA.solution : OMA.R_oeis_a113547_R1.H1 := OMA.Proof_oeis_a113547_R1_H1.main_proof
