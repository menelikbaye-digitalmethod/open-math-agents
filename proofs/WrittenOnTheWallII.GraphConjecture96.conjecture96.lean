import FormalConjectures.WrittenOnTheWallII.GraphConjecture96

/-! Shorter proof of Graffiti.pc Conjecture 96 via BFS-parent fiber counting. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture96.conjecture96 := by
  classical
  intro α _ _ _ G hG
  have nb (v : α) (s : Finset α) (hs : G.IsIndepSet (s : Set α)) (hn : ∀ x ∈ s, G.Adj v x) :
      s.card ≤ G.indepNeighborsCard v := by
    let f : s ↪ G.neighborSet v :=
      ⟨fun x => ⟨x.1, hn x.1 x.2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : G.neighborSet v => (z : α)) h)⟩
    have ht : (G.induce (G.neighborSet v)).IsIndepSet (s.attach.map f : Finset _) := by
      rintro _ ha _ hb hne
      obtain ⟨a, _, rfl⟩ := mem_map.mp ha; obtain ⟨b, _, rfl⟩ := mem_map.mp hb
      exact hs a.2 b.2 fun e => hne (Subtype.ext e)
    simpa [indepNeighborsCard] using ht.card_le_indepNum
  have pr (r x : α) (hx : x ≠ r) : ∃ y, G.Adj x y ∧ G.dist r y + 1 = G.dist r x := by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x r
    have hn : ¬ p.Nil := Walk.not_nil_of_ne hx
    refine ⟨p.snd, p.adj_snd hn, ?_⟩
    rw [G.dist_comm (u := r), G.dist_comm (u := r),
      ← length_eq_dist_of_subwalk hp (show p.IsSubwalk p by simp).tail, ← hp]
    exact Walk.length_tail_add_one hn
  let E := univ.image (distEven G)
  let N := univ.image (indepNeighborsCard G)
  let L := N.max' (by simp [N])
  have hL (v) : G.indepNeighborsCard v ≤ L := le_max' _ _ (mem_image_of_mem _ (mem_univ v))
  have hL1 : 1 ≤ L := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    obtain ⟨y, hy, _⟩ := pr b a hab
    simpa using (nb a {y} (by simp [IsIndepSet]) (by simpa using hy)).trans (hL a)
  change (G.indepNum : ℝ) ≤ 1 + (E.min' (by simp [E]) : ℝ) * ((L : ℝ) - 1)
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  by_cases hh : 2 ≤ L
  · obtain ⟨r, -, hr⟩ := mem_image.mp (E.min'_mem (by simp [E]))
    let pred (x : α) : α := if hx : x = r then r else (pr r x hx).choose
    have hp {x} (hx : x ≠ r) : G.Adj x (pred x) ∧ G.dist r (pred x) + 1 = G.dist r x := by
      simpa [pred, hx] using (pr r x hx).choose_spec
    let own (x : α) := if Even (G.dist r x) then x else pred x
    let ev := univ.filter fun x => Even (G.dist r x)
    have hcov : (s : Set α).MapsTo own ev := fun x _ => mem_filter.mpr ⟨mem_univ _, by
      by_cases he : Even (G.dist r x)
      · simp [own, he]
      · have hx : x ≠ r := by rintro rfl; simp at he
        have := (hp hx).2; simp only [own, if_neg he]; rw [Nat.even_iff] at he ⊢; omega⟩
    have hbd (v : α) (_ : v ∈ ev) : (s.filter fun x => own x = v).card ≤ (L - 1) + if v = r then 1 else 0 := by
      let F := s.filter fun x => own x = v
      change F.card ≤ _
      have hsub {x} (hx : x ∈ F) : x ∈ s := (mem_filter.mp hx).1
      have hch {x} (hx : x ∈ F) (hne : x ≠ v) : G.Adj v x ∧ G.dist r v + 1 = G.dist r x := by
        have ho := (mem_filter.mp hx).2
        by_cases he : Even (G.dist r x)
        · simp [own, he] at ho; exact (hne ho).elim
        · have hxr : x ≠ r := by rintro rfl; simp at he
          have heq : pred x = v := by simpa [own, he] using ho
          exact heq ▸ ⟨(hp hxr).1.symm, (hp hxr).2⟩
      by_cases hvs : v ∈ s
      · have : F ⊆ {v} := fun x hx => mem_singleton.mpr (by_contra fun hne =>
          hs.isIndepSet (hsub hx) hvs hne (hch hx hne).1.symm)
        have : F.card ≤ 1 := by simpa using card_le_card this
        omega
      · have hne {x} (hx : x ∈ F) : x ≠ v := fun e => hvs (e ▸ hsub hx)
        have hFI : G.IsIndepSet (F : Set α) := fun _ hx _ hy hxy => hs.isIndepSet (hsub hx) (hsub hy) hxy
        have hFN : ∀ x ∈ F, G.Adj v x := fun _ hx => (hch hx (hne hx)).1
        by_cases hvr : v = r
        · have := (nb v F hFI hFN).trans (hL v); simp [hvr]; omega
        · obtain ⟨hadj, hd⟩ := hp hvr
          have hnot : pred v ∉ F := fun hm => by have := (hch hm (hne hm)).2; omega
          have hsep {x} (hx : x ∈ F) : ¬ G.Adj (pred v) x := fun ha => by
            have := (hch hx (hne hx)).2
            have htri : G.dist r x ≤ G.dist r (pred v) + G.dist (pred v) x := hG.dist_triangle
            rw [dist_eq_one_iff_adj.mpr ha] at htri; omega
          have hI : G.IsIndepSet (↑(insert (pred v) F) : Set α) := by
            intro x hx y hy hxy
            rcases mem_insert.mp (mem_coe.mp hx) with rfl | hx <;>
              rcases mem_insert.mp (mem_coe.mp hy) with rfl | hy
            · exact (hxy rfl).elim
            · exact hsep hy
            · exact fun ha => hsep hx ha.symm
            · exact hFI hx hy hxy
          have hN : ∀ x ∈ insert (pred v) F, G.Adj v x := fun x hx =>
            (mem_insert.mp hx).elim (· ▸ hadj) (hFN x)
          have hcard := (nb v _ hI hN).trans (hL v)
          rw [card_insert_of_notMem hnot] at hcard; simp [hvr]; omega
    have hcnt : G.indepNum ≤ 1 + E.min' (by simp [E]) * (L - 1) := by
      rw [← hs.card_eq, ← hr, card_eq_sum_card_fiberwise hcov]
      calc ∑ v ∈ ev, (s.filter fun x => own x = v).card
          ≤ ∑ v ∈ ev, ((L - 1) + if v = r then 1 else 0) := sum_le_sum hbd
        _ = 1 + G.distEven r * (L - 1) := by simp [sum_add_distrib, Nat.add_comm, ev, distEven]
    have hreal : (G.indepNum : ℝ) ≤ ((1 + E.min' (by simp [E]) * (L - 1) : ℕ) : ℝ) := by exact_mod_cast hcnt
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hL1] using hreal
  · have hLeq : L = 1 := by omega
    have hwalk : ∀ {a b : α}, G.Walk a b → a = b ∨ G.Adj a b := by
      intro a b w
      induction w with
      | nil => exact Or.inl rfl
      | @cons u v c h _ ih =>
        rcases ih with rfl | ha
        · exact Or.inr h
        · by_cases huc : u = c
          · exact Or.inl huc
          · refine Or.inr (by_contra fun hnac => ?_)
            have hI : G.IsIndepSet (({u, c} : Finset α) : Set α) := by
              intro x hx y hy hxy
              simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hxy rfl).elim
              · exact hnac
              · exact fun e => hnac e.symm
              · exact (hxy rfl).elim
            have hN : ∀ x ∈ ({u, c} : Finset α), G.Adj v x := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx; exact h.symm; rw [mem_singleton.mp hx]; exact ha
            have := (nb v {u, c} hI hN).trans (hL v)
            rw [card_pair huc] at this; omega
    have h1 : G.indepNum ≤ 1 := hs.card_eq ▸ card_le_one.mpr fun a ha b hb =>
      by_contra fun hab => hs.isIndepSet ha hb hab ((hwalk (hG a b).some).resolve_left hab)
    simp only [hLeq, Nat.cast_one, sub_self, mul_zero, add_zero]
    exact_mod_cast h1
