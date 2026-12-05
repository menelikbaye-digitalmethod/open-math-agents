import OMAStatements.S_mo_129341

namespace Ramsey129341

open OMA.S_mo_129341 Cardinal Set

abbrev Base (κ : Cardinal) := κ.ord.ToType

lemma small_initial {κ : Cardinal} (hκ : ℵ₀ ≤ κ) (x : Base κ) :
    Cardinal.mk (Set.Iic x) < κ := by
  have h := Cardinal.mk_Iic_lt x (by simp) (by simpa only [Cardinal.mk_ord_toType] using hκ)
  simpa only [Cardinal.mk_ord_toType] using h

lemma full_tail {κ : Cardinal} (hκ : ℵ₀ ≤ κ) {H : Set (Base κ)}
    (hH : Cardinal.mk H = κ) (x : Base κ) :
    Cardinal.mk (H ∩ Set.Ioi x : Set (Base κ)) = κ := by
  have hle : Cardinal.mk (H ∩ Set.Ioi x : Set (Base κ)) ≤ κ := by
    exact (Cardinal.mk_le_mk_of_subset (Set.inter_subset_left : H ∩ Set.Ioi x ⊆ H)).trans_eq hH
  apply hle.antisymm
  by_contra! hlt
  have hsmall := Cardinal.add_lt_of_lt hκ hlt (small_initial hκ x)
  have hcover := Cardinal.le_mk_sdiff_add_mk H (Set.Iic x)
  have hs : H \ Set.Iic x = H ∩ Set.Ioi x := by ext y; simp
  rw [hs, hH] at hcover
  exact hsmall.not_ge hcover

lemma countable_bound {κ : Cardinal} (hκ : ℵ₀ ≤ κ) {n : ℕ}
    (h : BoundedColors κ n) (b : ℕ → Base κ) :
    ∃ x, ∀ i, b i ≤ x := by
  classical
  by_contra! hcof
  -- Singleton colors would place a full-sized set in finitely many initial segments.
  have cover (x : Base κ) : ∃ i, x ≤ b i := by
    obtain ⟨i, hi⟩ := hcof x
    exact ⟨i, hi.le⟩
  let col : Finset (Base κ) → ℕ := fun s =>
    if hs : s.Nonempty then (cover (s.min' hs)).choose else 0
  have hcol (x : Base κ) : x ≤ b (col {x}) := by
    have hs : ({x} : Finset (Base κ)).Nonempty := Finset.singleton_nonempty _
    have hmin : ({x} : Finset (Base κ)).min' hs = x := Finset.min'_singleton x
    simpa only [col, dif_pos hs, hmin] using (cover x).choose_spec
  obtain ⟨H, hH, hh⟩ := h col
  obtain ⟨C, _, hc⟩ := hh 1
  have : Nonempty (Base κ) := Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans_le hκ))
  obtain ⟨z, hz⟩ := (C.finite_toSet.image b).bddAbove
  have hsub : H ⊆ Set.Iic z := by
    intro x hx
    have hc' : col {x} ∈ C := hc {x} (by simpa only [Finset.coe_singleton, singleton_subset_iff]) (by simp)
    exact (hcol x).trans (hz ⟨col {x}, hc', rfl⟩)
  exact (small_initial hκ z).not_ge (hH.symm.le.trans (Cardinal.mk_le_mk_of_subset hsub))

variable {α : Type*}

def slice (l : List α) (start len : ℕ) : List α := (l.drop start).take len

lemma slice_append_prefix {l t : List α} {start len : ℕ} (h : start + len ≤ l.length) :
    slice (l ++ t) start len = slice l start len := by
  unfold slice
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  rw [List.length_drop]
  omega

lemma slice_append_suffix {l t : List α} {L M : ℕ} (hl : l.length = L) (ht : t.length = M) :
    slice (l ++ t) L M = t := by
  subst L M
  simp [slice]

variable [LinearOrder α]

def signature (c : Finset α → ℕ) (l : List α) : List (List ℕ) :=
  (List.range (l.length + 1)).map fun start =>
    (List.range (l.length - start + 1)).map fun len => c ((slice l start len).toFinset)

lemma signature_eq_at {c : Finset α → ℕ} {l t : List α} (hlen : l.length = t.length)
    (he : signature c l = signature c t) {start len : ℕ}
    (h : start + len ≤ l.length) :
    c ((slice l start len).toFinset) = c ((slice t start len).toFinset) := by
  unfold signature at he
  rw [← hlen] at he
  apply List.map_inj_left.mp (List.map_inj_left.mp he start (List.mem_range.mpr (by omega))) len
  exact List.mem_range.mpr (by omega)

lemma signature_prefix {c : Finset α → ℕ} {l l' t : List α}
    (hl : l.length = l'.length)
    (he : signature c (l ++ t) = signature c (l' ++ t)) :
    signature c l = signature c l' := by
  unfold signature
  rw [← hl]
  apply List.map_inj_left.mpr
  intro start hs
  apply List.map_inj_left.mpr
  intro len hm
  have hs' := List.mem_range.mp hs
  have hm' := List.mem_range.mp hm
  have h₁ : start + len ≤ l.length := by omega
  have h₂ : start + len ≤ l'.length := by omega
  have h := signature_eq_at (by simp [hl]) he (start := start) (len := len)
    (by simp; omega)
  simpa only [slice_append_prefix h₁, slice_append_prefix h₂] using h

def Good (H : Set α) (l : List α) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ x ∈ l, x ∈ H

lemma good_append {H : Set α} {l t : List α} (hl : Good H l) (ht : Good H t)
    (h : ∀ x ∈ l, ∀ y ∈ t, x < y) : Good H (l ++ t) := by
  refine ⟨List.pairwise_append.mpr ⟨hl.1, ht.1, h⟩, ?_⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (hl.2 x) (ht.2 x)

lemma amplify [Nonempty α] {H : Set α} {c : Finset α → ℕ} {m : ℕ}
    (hbad : ∀ b : α, ∃ l t : List α,
      Good H l ∧ Good H t ∧ l.length = m ∧ t.length = m ∧
        (∀ x ∈ l, b < x) ∧ (∀ x ∈ t, b < x) ∧ c l.toFinset ≠ c t.toFinset) :
    ∀ k : ℕ, ∃ (L : ℕ) (f : Fin (k + 1) → List α),
      (∀ i, Good H (f i) ∧ (f i).length = L) ∧
        Function.Injective (fun i => signature c (f i)) := by
  classical
  intro k
  induction k with
  | zero =>
    exact ⟨0, fun _ => [], fun _ => ⟨by simp [Good], rfl⟩, fun i j _ => by apply Fin.ext; omega⟩
  | succ k ih =>
    obtain ⟨L, f, hf, hinj⟩ := ih
    let all := Finset.univ.biUnion (fun i => (f i).toFinset)
    obtain ⟨b, hb⟩ := all.finite_toSet.bddAbove
    have hle (i : Fin (k + 1)) (x : α) (hx : x ∈ f i) : x ≤ b :=
      hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hx⟩)
    obtain ⟨l, t, hl, ht, hlm, htm, hbl, hbt, hne⟩ := hbad b
    -- Keep the old distinctions in the prefixes and add one via the suffix.
    let f' : Fin (k + 2) → List α := Fin.cons (f 0 ++ t) (fun i => f i ++ l)
    refine ⟨L + m, f', ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        refine ⟨good_append (hf 0).1 ht (fun x hx y hy => (hle 0 x hx).trans_lt (hbt y hy)), ?_⟩
        simp [f', (hf 0).2, htm]
      | succ j =>
        refine ⟨good_append (hf j).1 hl (fun x hx y hy => (hle j x hx).trans_lt (hbl y hy)), ?_⟩
        simp [f', (hf j).2, hlm]
    · have hd (j : Fin (k + 1)) : signature c (f 0 ++ t) ≠ signature c (f j ++ l) := by
        intro he
        have key := signature_eq_at (by simp [(hf 0).2, (hf j).2, htm, hlm]) he
          (start := L) (len := m) (by simp [(hf 0).2, htm])
        rw [slice_append_suffix (hf 0).2 htm, slice_append_suffix (hf j).2 hlm] at key
        exact hne key.symm
      intro i j he
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact (hd _ he).elim
      · exact (hd _ he.symm).elim
      · congr 1
        apply hinj
        exact signature_prefix ((hf _).2.trans (hf _).2.symm) he

lemma sorted_toFinset {l : List α} (hl : l.Pairwise (· < ·)) :
    l.toFinset.sort = l := by
  apply (List.toFinset_sort (· ≤ ·) hl.nodup).2
  exact hl.imp fun h => h.le

end Ramsey129341

open OMA.S_mo_129341 Ramsey129341 Cardinal Set

theorem OMA.solution : type_of% @OMA.S_mo_129341.main := by
  classical
  intro κ n hκ _hn h c
  have : Nonempty (Base κ) := Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans_le hκ))
  let d : Finset (Base κ) → ℕ := fun s => Encodable.encode (signature c s.sort)
  obtain ⟨H, hH, hh⟩ := h d
  have hmono : ∀ m : ℕ, ∃ b : Base κ, ∀ s t : Finset (Base κ),
      (↑s : Set (Base κ)) ⊆ H ∩ Set.Ioi b → (↑t : Set (Base κ)) ⊆ H ∩ Set.Ioi b →
      s.card = m → t.card = m → c s = c t := by
    intro m
    by_contra! hbad
    have hb (b : Base κ) : ∃ l t : List (Base κ),
        Good H l ∧ Good H t ∧ l.length = m ∧ t.length = m ∧
          (∀ x ∈ l, b < x) ∧ (∀ x ∈ t, b < x) ∧ c l.toFinset ≠ c t.toFinset := by
      obtain ⟨s, t, hs, ht, hsm, htm, hne⟩ := hbad b
      refine ⟨s.sort, t.sort, ⟨s.sortedLT_sort.pairwise, ?_⟩, ⟨t.sortedLT_sort.pairwise, ?_⟩,
        by simpa using hsm, by simpa using htm, ?_, ?_, by simpa using hne⟩
      · intro x hx
        exact (hs ((Finset.mem_sort (· ≤ ·)).mp hx)).1
      · intro x hx
        exact (ht ((Finset.mem_sort (· ≤ ·)).mp hx)).1
      · intro x hx
        exact (hs ((Finset.mem_sort (· ≤ ·)).mp hx)).2
      · intro x hx
        exact (ht ((Finset.mem_sort (· ≤ ·)).mp hx)).2
    obtain ⟨L, f, hf, hfinj⟩ := amplify hb n
    obtain ⟨colors, hcolors, htake⟩ := hh L
    have hcards : n + 1 ≤ colors.card := by
      have hh' := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (n + 1))))
        (t := colors) (fun i => d (f i).toFinset) (fun i _ => ?_) (fun i _ j _ he => ?_)
      · simpa using hh'
      · apply htake
        · intro x hx
          exact (hf i).1.2 x (List.mem_toFinset.mp hx)
        · simpa only [List.toFinset_card_of_nodup (hf i).1.1.nodup] using (hf i).2
      · apply hfinj
        have he' := Encodable.encode_injective he
        simpa only [sorted_toFinset (hf i).1.1, sorted_toFinset (hf j).1.1] using he'
    omega
  choose b hb using hmono
  obtain ⟨x, hx⟩ := countable_bound hκ h b
  refine ⟨H ∩ Set.Ioi x, full_tail hκ hH x, ?_⟩
  intro s t hs ht hst
  have hsub : H ∩ Set.Ioi x ⊆ H ∩ Set.Ioi (b s.card) :=
    fun _ hy => ⟨hy.1, (hx s.card).trans_lt hy.2⟩
  exact hb s.card s t (hs.trans hsub) (ht.trans hsub) rfl hst.symm
